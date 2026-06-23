/* =========================================================================
   殺手數獨  Killer Sudoku — 遊戲邏輯
   ========================================================================= */
(function () {
  "use strict";

  const N = 9;

  /* ---------- 小工具 ---------- */
  const $ = (sel, root = document) => root.querySelector(sel);
  const boxOf = (r, c) => Math.floor(r / 3) * 3 + Math.floor(c / 3);
  const key = (r, c) => r + "," + c;

  function shuffle(a) {
    for (let i = a.length - 1; i > 0; i--) {
      const j = Math.floor(Math.random() * (i + 1));
      [a[i], a[j]] = [a[j], a[i]];
    }
    return a;
  }

  /* 安全存取 localStorage（在不支援的環境中靜默降級） */
  const store = {
    get(k) { try { return JSON.parse(localStorage.getItem(k)); } catch { return null; } },
    set(k, v) { try { localStorage.setItem(k, JSON.stringify(v)); } catch {} },
  };

  /* ---------- 產生完整解答（隨機回溯） ---------- */
  function generateSolution() {
    const g = Array.from({ length: N }, () => Array(N).fill(0));
    const safe = (r, c, n) => {
      for (let i = 0; i < N; i++) {
        if (g[r][i] === n || g[i][c] === n) return false;
      }
      const br = Math.floor(r / 3) * 3, bc = Math.floor(c / 3) * 3;
      for (let i = 0; i < 3; i++)
        for (let j = 0; j < 3; j++)
          if (g[br + i][bc + j] === n) return false;
      return true;
    };
    const fill = (pos) => {
      if (pos === 81) return true;
      const r = Math.floor(pos / 9), c = pos % 9;
      for (const n of shuffle([1, 2, 3, 4, 5, 6, 7, 8, 9])) {
        if (safe(r, c, n)) {
          g[r][c] = n;
          if (fill(pos + 1)) return true;
          g[r][c] = 0;
        }
      }
      return false;
    };
    fill(0);
    return g;
  }

  /* ---------- 把棋盤切成籠子（cages） ----------
     由種子格隨機向外生長；籠子內數字不可重複。
     難度控制籠子大小分布，越大越難。 */
  const DIFF = {
    easy:   { sizes: [1, 2, 2, 2, 3], mergeSingles: false },
    medium: { sizes: [2, 2, 3, 3, 4], mergeSingles: true },
    hard:   { sizes: [3, 3, 4, 4, 5], mergeSingles: true },
  };

  function buildCages(sol, diff) {
    const cfg = DIFF[diff] || DIFF.medium;
    const cageOf = Array.from({ length: N }, () => Array(N).fill(-1));
    const cages = [];
    const cells = [];
    for (let r = 0; r < N; r++) for (let c = 0; c < N; c++) cells.push([r, c]);
    shuffle(cells);

    const free = (r, c) =>
      r >= 0 && r < N && c >= 0 && c < N && cageOf[r][c] === -1;

    for (const [sr, sc] of cells) {
      if (cageOf[sr][sc] !== -1) continue;
      const target = cfg.sizes[Math.floor(Math.random() * cfg.sizes.length)];
      const id = cages.length;
      const members = [[sr, sc]];
      const used = new Set([sol[sr][sc]]);
      cageOf[sr][sc] = id;

      while (members.length < target) {
        // 收集所有「目前籠子」邊界上、可加入的鄰格
        const cand = [];
        for (const [r, c] of members) {
          for (const [dr, dc] of [[-1, 0], [1, 0], [0, -1], [0, 1]]) {
            const nr = r + dr, nc = c + dc;
            if (free(nr, nc) && !used.has(sol[nr][nc])) cand.push([nr, nc]);
          }
        }
        if (!cand.length) break;
        const [nr, nc] = cand[Math.floor(Math.random() * cand.length)];
        cageOf[nr][nc] = id;
        used.add(sol[nr][nc]);
        members.push([nr, nc]);
      }
      cages.push({ id, cells: members });
    }

    // 清理：把孤立的單格籠子併入相鄰、且不重複數字的籠子（中／難）
    if (cfg.mergeSingles) {
      for (const cage of cages) {
        if (cage.cells.length !== 1) continue;
        const [r, c] = cage.cells[0];
        const digit = sol[r][c];
        for (const [dr, dc] of shuffle([[-1, 0], [1, 0], [0, -1], [0, 1]])) {
          const nr = r + dr, nc = c + dc;
          if (nr < 0 || nr >= N || nc < 0 || nc >= N) continue;
          const tid = cageOf[nr][nc];
          if (tid === cage.id) continue;
          const tgt = cages[tid];
          if (tgt.cells.length >= 6) continue;
          if (tgt.cells.some(([tr, tc]) => sol[tr][tc] === digit)) continue;
          tgt.cells.push([r, c]);
          cageOf[r][c] = tid;
          cage.cells = [];
          break;
        }
      }
    }

    // 重新編號、算加總、找左上角格放標籤
    const result = [];
    for (const cage of cages) {
      if (!cage.cells.length) continue;
      const id = result.length;
      let sum = 0, anchor = cage.cells[0];
      for (const [r, c] of cage.cells) {
        cageOf[r][c] = id;
        sum += sol[r][c];
        if (r < anchor[0] || (r === anchor[0] && c < anchor[1])) anchor = [r, c];
      }
      result.push({ id, cells: cage.cells, sum, anchor });
    }
    return { cages: result, cageOf };
  }

  /* ========================================================================= */
  /*  遊戲狀態                                                                  */
  /* ========================================================================= */
  const state = {
    solution: null,
    cages: null,
    cageOf: null,
    values: null,     // 9×9 數字（0 = 空）
    notes: null,      // 9×9 Set
    selected: null,   // {r,c}
    notesMode: false,
    difficulty: "medium",
    mistakes: 0,
    hints: 0,
    elapsed: 0,
    timer: null,
    solved: false,
    history: [],
  };

  /* ---------- DOM 參照 ---------- */
  const boardEl = $("#board");
  const cellEls = [];       // cellEls[r][c]
  const padEls = {};        // 1..9 按鈕
  const els = {
    timer: $("#timer"),
    mistakes: $("#mistakes"),
    message: $("#message"),
    notesBtn: $("#notesBtn"),
    overlay: $("#overlay"),
    finalTime: $("#finalTime"),
    finalDiff: $("#finalDiff"),
  };

  /* ---------- 建立棋盤 DOM（每局重建一次） ---------- */
  function buildBoard() {
    boardEl.innerHTML = "";
    cellEls.length = 0;
    const { cageOf } = state;

    for (let r = 0; r < N; r++) {
      const row = [];
      for (let c = 0; c < N; c++) {
        const cell = document.createElement("div");
        cell.className = "cell";
        cell.dataset.r = r;
        cell.dataset.c = c;

        // 籠子外框：朝向不同籠子（或界外）的邊畫虛線
        const outline = document.createElement("div");
        outline.className = "cage-outline";
        const id = cageOf[r][c];
        if (r === 0 || cageOf[r - 1][c] !== id) outline.classList.add("t");
        if (r === N - 1 || cageOf[r + 1][c] !== id) outline.classList.add("b");
        if (c === 0 || cageOf[r][c - 1] !== id) outline.classList.add("l");
        if (c === N - 1 || cageOf[r][c + 1] !== id) outline.classList.add("r");
        cell.appendChild(outline);

        // 候選筆記
        const notes = document.createElement("div");
        notes.className = "notes";
        for (let i = 1; i <= 9; i++) {
          const s = document.createElement("span");
          s.dataset.n = i;
          notes.appendChild(s);
        }
        cell.appendChild(notes);

        // 主數字
        const val = document.createElement("span");
        val.className = "val";
        cell.appendChild(val);

        cell.addEventListener("click", () => selectCell(r, c));
        boardEl.appendChild(cell);
        row.push(cell);
      }
      cellEls.push(row);
    }

    // 籠子加總標籤（放在每個籠子左上角格）
    for (const cage of state.cages) {
      const [r, c] = cage.anchor;
      const tag = document.createElement("span");
      tag.className = "cage-sum";
      tag.textContent = cage.sum;
      cellEls[r][c].appendChild(tag);
    }

    // 3×3 粗框覆蓋層
    const frame = document.createElement("div");
    frame.className = "box-frame";
    boardEl.appendChild(frame);
  }

  /* ========================================================================= */
  /*  衝突檢查（不洩漏解答，只依殺手數獨規則）                                  */
  /* ========================================================================= */
  function computeConflicts() {
    const v = state.values;
    const bad = new Set();

    // 行、列、宮重複
    const scan = (cellsList) => {
      const seen = {};
      for (const [r, c] of cellsList) {
        const n = v[r][c];
        if (!n) continue;
        if (seen[n]) { bad.add(key(r, c)); bad.add(seen[n]); }
        else seen[n] = key(r, c);
      }
    };
    for (let i = 0; i < N; i++) {
      scan(Array.from({ length: N }, (_, j) => [i, j]));            // 行
      scan(Array.from({ length: N }, (_, j) => [j, i]));            // 列
      const br = Math.floor(i / 3) * 3, bc = (i % 3) * 3;
      const box = [];
      for (let a = 0; a < 3; a++) for (let b = 0; b < 3; b++) box.push([br + a, bc + b]);
      scan(box);                                                    // 宮
    }

    // 籠子：數字重複 / 加總溢出或不符
    const overSum = new Set();
    for (const cage of state.cages) {
      const seen = {};
      let sum = 0, filled = 0;
      for (const [r, c] of cage.cells) {
        const n = v[r][c];
        if (!n) continue;
        filled++; sum += n;
        if (seen[n]) { bad.add(key(r, c)); bad.add(seen[n]); }
        else seen[n] = key(r, c);
      }
      if (sum > cage.sum || (filled === cage.cells.length && sum !== cage.sum)) {
        overSum.add(cage.id);
        if (filled === cage.cells.length)
          for (const [r, c] of cage.cells) bad.add(key(r, c));
      }
    }
    return { bad, overSum };
  }

  /* ========================================================================= */
  /*  畫面更新                                                                  */
  /* ========================================================================= */
  function render(popCell) {
    const { values, notes, selected } = state;
    const { bad, overSum } = computeConflicts();
    const selVal = selected ? values[selected.r][selected.c] : 0;

    for (let r = 0; r < N; r++) {
      for (let c = 0; c < N; c++) {
        const cell = cellEls[r][c];
        const n = values[r][c];
        const valEl = cell.querySelector(".val");
        valEl.textContent = n || "";

        // 候選
        const noteSet = notes[r][c];
        const showNotes = !n && noteSet.size > 0;
        cell.querySelector(".notes").style.display = showNotes ? "grid" : "none";
        cell.querySelectorAll(".notes span").forEach((s) => {
          s.textContent = (!n && noteSet.has(+s.dataset.n)) ? s.dataset.n : "";
        });

        // 清狀態
        cell.classList.remove("selected", "peer", "match", "conflict");

        if (selected) {
          const isSel = r === selected.r && c === selected.c;
          if (isSel) cell.classList.add("selected");
          else if (r === selected.r || c === selected.c ||
                   boxOf(r, c) === boxOf(selected.r, selected.c)) {
            cell.classList.add("peer");
          }
          if (!isSel && n && selVal && n === selVal) cell.classList.add("match");
        }
        if (bad.has(key(r, c))) cell.classList.add("conflict");
      }
    }

    // 籠子加總標籤標紅
    for (const cage of state.cages) {
      const [r, c] = cage.anchor;
      const tag = cellEls[r][c].querySelector(".cage-sum");
      if (tag) tag.style.color = overSum.has(cage.id) ? "var(--error)" : "";
    }

    if (popCell) {
      const cell = cellEls[popCell.r][popCell.c];
      cell.classList.remove("pop"); void cell.offsetWidth; cell.classList.add("pop");
    }

    updatePad();
  }

  function updatePad() {
    // 數字鍵盤：某數字已用滿 9 次則淡出
    const count = Array(10).fill(0);
    for (let r = 0; r < N; r++)
      for (let c = 0; c < N; c++) {
        const n = state.values[r][c];
        if (n) count[n]++;
      }
    for (let n = 1; n <= 9; n++) {
      const left = 9 - count[n];
      padEls[n].classList.toggle("done", left <= 0);
      padEls[n].querySelector(".left").textContent = left > 0 ? left : "";
    }
  }

  /* ========================================================================= */
  /*  互動                                                                      */
  /* ========================================================================= */
  function selectCell(r, c) {
    state.selected = { r, c };
    render();
  }

  function snapshot() {
    state.history.push({
      values: state.values.map((row) => row.slice()),
      notes: state.notes.map((row) => row.map((s) => [...s])),
    });
    if (state.history.length > 200) state.history.shift();
  }

  function undo() {
    const prev = state.history.pop();
    if (!prev) return;
    state.values = prev.values.map((row) => row.slice());
    state.notes = prev.notes.map((row) => row.map((arr) => new Set(arr)));
    render();
    save();
  }

  function inputNumber(n) {
    if (state.solved || !state.selected) return;
    const { r, c } = state.selected;
    snapshot();

    if (state.notesMode) {
      if (state.values[r][c]) state.values[r][c] = 0; // 切到候選就清掉填值
      const set = state.notes[r][c];
      set.has(n) ? set.delete(n) : set.add(n);
    } else {
      if (state.values[r][c] === n) {
        state.values[r][c] = 0;                       // 再按一次取消
      } else {
        // 算錯誤（與解答比對，但畫面上不直接顯示解答）
        if (n !== state.solution[r][c]) {
          state.mistakes++;
          els.mistakes.textContent = state.mistakes;
        }
        state.values[r][c] = n;
        state.notes[r][c].clear();
      }
    }
    render(state.selected);
    setMessage("");
    save();
    checkWin();
  }

  function erase() {
    if (state.solved || !state.selected) return;
    const { r, c } = state.selected;
    snapshot();
    state.values[r][c] = 0;
    state.notes[r][c].clear();
    render();
    save();
  }

  function toggleNotes() {
    state.notesMode = !state.notesMode;
    els.notesBtn.classList.toggle("on", state.notesMode);
    els.notesBtn.setAttribute("aria-pressed", state.notesMode);
  }

  function hint() {
    if (state.solved || !state.selected) return;
    const { r, c } = state.selected;
    if (state.values[r][c] === state.solution[r][c]) {
      setMessage("這格已經正確了。", "good");
      return;
    }
    snapshot();
    state.values[r][c] = state.solution[r][c];
    state.notes[r][c].clear();
    cellEls[r][c].classList.add("hinted");
    state.hints++;
    render(state.selected);
    setMessage("已提示 1 格（提示用了 " + state.hints + " 次）", "good");
    save();
    checkWin();
  }

  function check() {
    let wrong = 0, empty = 0;
    for (let r = 0; r < N; r++)
      for (let c = 0; c < N; c++) {
        const n = state.values[r][c];
        if (!n) empty++;
        else if (n !== state.solution[r][c]) wrong++;
      }
    if (wrong === 0 && empty === 0) { checkWin(); return; }
    if (wrong === 0) setMessage("目前都正確，還剩 " + empty + " 格。", "good");
    else setMessage("有 " + wrong + " 格填錯了。", "bad");
  }

  function setMessage(text, kind) {
    els.message.textContent = text;
    els.message.className = "message" + (kind ? " " + kind : "");
  }

  /* ---------- 鍵盤 ---------- */
  function onKey(e) {
    const k = e.key;
    if (k >= "1" && k <= "9") { inputNumber(+k); e.preventDefault(); return; }
    if (k === "0" || k === "Backspace" || k === "Delete") { erase(); e.preventDefault(); return; }
    if (k === "n" || k === "N") { toggleNotes(); e.preventDefault(); return; }
    if (k === "h" || k === "H") { hint(); e.preventDefault(); return; }

    if (!state.selected) return;
    let { r, c } = state.selected;
    if (k === "ArrowUp") r = (r + 8) % 9;
    else if (k === "ArrowDown") r = (r + 1) % 9;
    else if (k === "ArrowLeft") c = (c + 8) % 9;
    else if (k === "ArrowRight") c = (c + 1) % 9;
    else return;
    e.preventDefault();
    selectCell(r, c);
  }

  /* ========================================================================= */
  /*  計時                                                                      */
  /* ========================================================================= */
  function fmt(sec) {
    const m = Math.floor(sec / 60), s = sec % 60;
    return String(m).padStart(2, "0") + ":" + String(s).padStart(2, "0");
  }
  function startTimer() {
    stopTimer();
    state.timer = setInterval(() => {
      if (document.hidden || state.solved) return;
      state.elapsed++;
      els.timer.textContent = fmt(state.elapsed);
      if (state.elapsed % 5 === 0) save();
    }, 1000);
  }
  function stopTimer() { if (state.timer) clearInterval(state.timer); state.timer = null; }

  /* ========================================================================= */
  /*  勝利                                                                      */
  /* ========================================================================= */
  function checkWin() {
    for (let r = 0; r < N; r++)
      for (let c = 0; c < N; c++)
        if (state.values[r][c] !== state.solution[r][c]) return;

    state.solved = true;
    stopTimer();
    state.selected = null;
    render();

    const diffName = { easy: "簡單", medium: "中等", hard: "困難" }[state.difficulty];
    els.finalTime.textContent = fmt(state.elapsed);
    els.finalDiff.textContent = "難度 " + diffName + " · 失誤 " +
      state.mistakes + " · 提示 " + state.hints;

    // 最佳紀錄
    const best = store.get("ks_best") || {};
    const cur = best[state.difficulty];
    if (state.hints === 0 && (!cur || state.elapsed < cur)) {
      best[state.difficulty] = state.elapsed;
      store.set("ks_best", best);
    }
    store.set("ks_save", null);
    setTimeout(() => els.overlay.classList.add("show"), 350);
  }

  /* ========================================================================= */
  /*  存檔 / 讀檔                                                               */
  /* ========================================================================= */
  function save() {
    if (state.solved) return;
    store.set("ks_save", {
      difficulty: state.difficulty,
      solution: state.solution,
      cageOf: state.cageOf,
      cages: state.cages.map((g) => ({ id: g.id, cells: g.cells, sum: g.sum, anchor: g.anchor })),
      values: state.values,
      notes: state.notes.map((row) => row.map((s) => [...s])),
      mistakes: state.mistakes,
      hints: state.hints,
      elapsed: state.elapsed,
    });
  }

  function loadSaved() {
    const s = store.get("ks_save");
    if (!s || !s.solution || !s.cages) return false;
    state.difficulty = s.difficulty || "medium";
    state.solution = s.solution;
    state.cageOf = s.cageOf;
    state.cages = s.cages;
    state.values = s.values;
    state.notes = s.notes.map((row) => row.map((arr) => new Set(arr)));
    state.mistakes = s.mistakes || 0;
    state.hints = s.hints || 0;
    state.elapsed = s.elapsed || 0;
    state.solved = false;
    state.selected = null;
    state.history = [];
    return true;
  }

  /* ========================================================================= */
  /*  新局                                                                      */
  /* ========================================================================= */
  function newGame(diff) {
    state.difficulty = diff || state.difficulty;
    state.solution = generateSolution();
    const { cages, cageOf } = buildCages(state.solution, state.difficulty);
    state.cages = cages;
    state.cageOf = cageOf;
    state.values = Array.from({ length: N }, () => Array(N).fill(0));
    state.notes = Array.from({ length: N }, () => Array.from({ length: N }, () => new Set()));
    state.selected = null;
    state.notesMode = false;
    els.notesBtn.classList.remove("on");
    els.notesBtn.setAttribute("aria-pressed", "false");
    state.mistakes = 0;
    state.hints = 0;
    state.elapsed = 0;
    state.solved = false;
    state.history = [];
    afterLoad();
  }

  function afterLoad() {
    els.mistakes.textContent = state.mistakes;
    els.timer.textContent = fmt(state.elapsed);
    setMessage("");
    syncDiffButtons();
    buildBoard();
    render();
    startTimer();
    save();
  }

  function syncDiffButtons() {
    document.querySelectorAll("[data-diff]").forEach((b) => {
      b.setAttribute("aria-pressed", b.dataset.diff === state.difficulty);
    });
  }

  /* ========================================================================= */
  /*  接線                                                                      */
  /* ========================================================================= */
  function wire() {
    // 數字鍵盤
    const pad = $("#pad");
    for (let n = 1; n <= 9; n++) {
      const b = document.createElement("button");
      b.innerHTML = n + '<span class="left"></span>';
      b.addEventListener("click", () => inputNumber(n));
      pad.appendChild(b);
      padEls[n] = b;
    }

    document.querySelectorAll("[data-diff]").forEach((b) =>
      b.addEventListener("click", () => {
        if (b.dataset.diff === state.difficulty &&
            !confirm("已經是這個難度，要重新開一局嗎？")) return;
        newGame(b.dataset.diff);
      })
    );

    $("#newGame").addEventListener("click", () => {
      if (confirm("開始新的一局？目前進度會清除。")) newGame();
    });
    $("#undoBtn").addEventListener("click", undo);
    $("#eraseBtn").addEventListener("click", erase);
    els.notesBtn.addEventListener("click", toggleNotes);
    $("#hintBtn").addEventListener("click", hint);
    $("#checkBtn").addEventListener("click", check);
    $("#playAgain").addEventListener("click", () => {
      els.overlay.classList.remove("show");
      newGame();
    });
    els.overlay.addEventListener("click", (e) => {
      if (e.target === els.overlay) els.overlay.classList.remove("show");
    });

    document.addEventListener("keydown", onKey);

    // 顯示最佳紀錄
    const best = store.get("ks_best");
    if (best) {
      const parts = [];
      const names = { easy: "簡單", medium: "中等", hard: "困難" };
      for (const d of ["easy", "medium", "hard"])
        if (best[d]) parts.push(names[d] + " " + fmt(best[d]));
      if (parts.length) $("#bestTimes").textContent = "最佳（無提示）：" + parts.join(" · ");
    }
  }

  /* ---------- 啟動 ---------- */
  function init() {
    wire();
    if (loadSaved()) afterLoad();
    else newGame("medium");
  }

  if (document.readyState === "loading")
    document.addEventListener("DOMContentLoaded", init);
  else init();
})();
