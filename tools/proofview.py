#!/usr/bin/env python3
"""proofview: all the files here in one page, for reading in a browser.

    python3 tools/proofview.py            write tools/proofview.html, and open it
    python3 tools/proofview.py --no-open  only write it

The page needs no network and no server, and can be copied anywhere. It has colours for each language here.
A file that is dropped on the page is shown in the same way. Run this again after a change.

Made from larkview.py in the repository stack.
"""

import json
import os
import sys
import webbrowser

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
OUT = os.path.join(HERE, "proofview.html")

# The folders in the order in which README.md presents them.
ORDER = ["Common", "While", "Grow", "Enkel", "Basal", "Lambda", "Lark", "Lcore", "Book", "spec", "tools"]
PARTS = ["Proof", "Check", "Prove", "hott", "Cubical", "tests", "probes"]
KINDS = {".lean", ".lark", ".while", ".prove", ".lcore", ".cub", ".txt", ".c", ".h", ".md", ".sh", ".py",
         ".tex", ".toml", ".lua", ".css", ".yaml"}


def place(path):
    """Where a file comes in the list: first the top, then the folders in ORDER and PARTS."""
    *folders, name = path.split(os.sep)
    def number(i, f):
        known = ORDER if i == 0 else PARTS
        return (known.index(f) if f in known else len(known), f)
    return ([number(i, f) for i, f in enumerate(folders)], name != "README.md", name)


def collect():
    files = []
    for folder, below, names in os.walk(ROOT):
        below[:] = [d for d in below if not d.startswith(".") and d != "__pycache__"]
        for name in names:
            if name != "Makefile" and os.path.splitext(name)[1] not in KINDS:
                continue
            path = os.path.relpath(os.path.join(folder, name), ROOT)
            with open(os.path.join(folder, name), encoding="utf-8") as f:
                files.append({"path": path, "group": os.path.dirname(path) or "proof", "name": name, "text": f.read()})
    return sorted(files, key=lambda f: place(f["path"]))


def build_html(files):
    # "<" is written so that no text can end the script element
    data = json.dumps(files, ensure_ascii=False).replace("<", "\\u003c")
    return HTML_TEMPLATE.replace("__COUNT__", str(len(files))).replace("/*__DATA__*/", data)


HTML_TEMPLATE = r"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>proof</title>
<style>
:root{
  --bg:#ffffff; --panel:#f6f7f9; --border:#e2e5ea; --fg:#1c2024;
  --muted:#71767e; --accent:#4a4496; --sel:#e9e7f6;
  --kw:#8a2f7b; --typ:#1f6d5a; --str:#a3322a; --com:#71767e;
  --num:#8a5a00; --fn:#2b4a9b; --pun:#4a4f57; --ref:#7a5b00;
}
:root[data-theme="dark"]{
  --bg:#15171b; --panel:#1b1e24; --border:#2a2e36; --fg:#dfe3e8;
  --muted:#8a9099; --accent:#a9a2e6; --sel:#2c2960;
  --kw:#e08fce; --typ:#63c7a8; --str:#e7938a; --com:#7f858e;
  --num:#d8a24a; --fn:#8aa6ea; --pun:#9aa0a8; --ref:#d8b45a;
}
@media (prefers-color-scheme: dark){
  :root:not([data-theme="light"]){
    --bg:#15171b; --panel:#1b1e24; --border:#2a2e36; --fg:#dfe3e8;
    --muted:#8a9099; --accent:#a9a2e6; --sel:#2c2960;
    --kw:#e08fce; --typ:#63c7a8; --str:#e7938a; --com:#7f858e;
    --num:#d8a24a; --fn:#8aa6ea; --pun:#9aa0a8; --ref:#d8b45a;
  }
}
*{box-sizing:border-box}
html,body{margin:0;height:100%}
body{
  font:14px/1.5 -apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,sans-serif;
  color:var(--fg);background:var(--bg);display:flex;height:100vh;overflow:hidden;
}
#side{
  width:300px;min-width:220px;max-width:52vw;flex:0 0 auto;background:var(--panel);
  border-right:1px solid var(--border);display:flex;flex-direction:column;
}
#side h1{
  font-size:14px;margin:0;padding:14px 14px 10px;letter-spacing:.02em;
  display:flex;align-items:center;gap:8px;
}
#side h1 .dot{color:var(--accent)}
#side h1 .count{color:var(--muted);font-weight:400;font-size:12px}
#filter{
  margin:0 12px 10px;padding:7px 10px;border:1px solid var(--border);
  border-radius:7px;background:var(--bg);color:var(--fg);font-size:13px;width:calc(100% - 24px);
}
#filter:focus{outline:2px solid var(--accent);outline-offset:-1px}
#list{overflow:auto;flex:1;padding-bottom:16px}
.grp{padding:9px 14px 3px;font-size:11px;font-weight:600;color:var(--muted);position:sticky;top:0;background:var(--panel)}
.file{padding:5px 14px 5px 20px;cursor:pointer;font-size:13px;
  white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.file:hover{background:var(--sel)}
.file.active{background:var(--sel);color:var(--accent);font-weight:600;
  box-shadow:inset 3px 0 0 var(--accent)}
#main{flex:1;display:flex;flex-direction:column;min-width:0}
#bar{
  display:flex;align-items:center;gap:12px;padding:10px 16px;
  border-bottom:1px solid var(--border);background:var(--panel);flex:0 0 auto;
}
#bar .name{font-weight:600;font-size:13px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
#bar .path{color:var(--muted);font-size:12px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
#bar .spacer{flex:1}
.btn{
  border:1px solid var(--border);background:var(--bg);color:var(--fg);
  padding:6px 12px;border-radius:7px;cursor:pointer;font-size:12px;
}
.btn:hover{border-color:var(--accent);color:var(--accent)}
#filesBtn{display:none}
#view{flex:1;overflow:auto;position:relative}
#drop{
  position:absolute;inset:0;display:none;align-items:center;justify-content:center;
  background:color-mix(in srgb,var(--accent) 12%,transparent);
  border:3px dashed var(--accent);color:var(--accent);font-size:18px;font-weight:600;z-index:5;
}
#drop.show{display:flex}
#empty{color:var(--muted);padding:40px;text-align:center;line-height:1.7}
pre.code{margin:0;padding:16px 16px 40px;font:13px/1.6 "SF Mono",Menlo,Consolas,
  "Liberation Mono",monospace;tab-size:4;font-variant-ligatures:none;display:grid;grid-template-columns:auto 1fr}
pre.code .ln{color:var(--muted);opacity:.55;text-align:right;padding-right:14px;
  user-select:none;white-space:pre}
pre.code .lc{white-space:pre;overflow-wrap:normal}
.t-kw{color:var(--kw);font-weight:600}
.t-typ{color:var(--typ)}
.t-str{color:var(--str)}
.t-com{color:var(--com);font-style:italic}
.t-num{color:var(--num)}
.t-fn{color:var(--fn)}
.t-pun{color:var(--pun)}
.t-ref{color:var(--ref);font-weight:600}
.doc{max-width:860px;padding:12px 32px 60px;font-size:15px;line-height:1.6}
/* On a narrow screen the list and the file take turns. */
@media (max-width:700px){
  #side{display:none;width:100%;max-width:none;border-right:0}
  body.files #side{display:flex}
  body.files #main{display:none}
  #filesBtn{display:block}
  #bar .name,#bar label{display:none}
  .doc{padding:4px 16px 40px}
}
.doc h1{font-size:25px}.doc h2{font-size:20px;margin-top:32px}.doc h3{font-size:16px;margin-top:26px}
.doc code,.doc pre{font:13px/1.55 "SF Mono",Menlo,Consolas,"Liberation Mono",monospace;font-variant-ligatures:none}
.doc code{background:var(--panel);padding:1px 4px;border-radius:4px;overflow-wrap:anywhere}
.doc pre{background:var(--panel);padding:12px 14px;border-radius:7px;overflow-x:auto}
.doc table{border-collapse:collapse;margin:14px 0}
.doc th,.doc td{border:1px solid var(--border);padding:5px 10px;text-align:left;vertical-align:top}
.doc td:first-child code{overflow-wrap:normal}
.doc a{color:var(--accent)}
</style>
</head>
<body>
<aside id="side">
  <h1><span class="dot">&#9679;</span> proof <span class="count" id="count">__COUNT__ files</span></h1>
  <input id="filter" type="search" placeholder="Find a file, or a word in the files" autocomplete="off">
  <div id="list"></div>
</aside>
<section id="main">
  <div id="bar">
    <button class="btn" id="filesBtn">Files</button>
    <div style="min-width:0">
      <div class="name" id="curName">No file open</div>
      <div class="path" id="curPath">Click a file, or drop one anywhere</div>
    </div>
    <div class="spacer"></div>
    <label class="btn" for="upload">Open file…</label>
    <input id="upload" type="file" style="display:none" multiple>
    <button class="btn" id="themeBtn" title="Toggle light/dark">&#9681;</button>
  </div>
  <div id="view">
    <div id="drop">Drop a file to read it</div>
    <div id="empty">
      <p><strong>Pick a file on the left</strong> to see it highlighted,<br>
      or drag a file onto this window.</p>
    </div>
  </div>
</section>

<script>
const FILES = /*__DATA__*/;

/* ---- Colours ------------------------------------------------------------- */
const words = s => new Set(s.split(/\s+/));
// line: a comment to the end of the line; block: a comment that can hold others, unless flat;
// inside: what begins a comment with theorems in it, which are coloured as code
const LANGS = {
  lean: {line:"--", block:["/-","-/"], str:true, kw:words(`import open namespace section end theorem lemma def abbrev
    structure inductive class instance deriving where example private protected partial mutual variable universe
    attribute set_option local scoped macro syntax notation infix infixl infixr prefix macro_rules noncomputable
    termination_by decreasing_by include omit extends by fun match with let have show from if then else do return
    for in while unless mut try catch throw intro intros rintro exact apply refine simp simpa simp_all rw omega
    cases rcases obtain induction constructor calc at using generalizing unfold subst split exists injection
    contradiction rfl decide only next case all_goals any_goals repeat first change specialize sorry`)},
  lark: {block:["(*","*)"], inside:"(*|", str:true, kw:words(`module import type fn let in if then else match with end of impl trait
    for measure where as and or not true false forall exists theorem by induction cases compute rewrite arith`)},
  "while": {line:"--", kw:words("requires ensures while do end if then else invariant measure skip and or not true false")},
  prove: {line:"--", str:true, kw:words(`import def theorem data where by match with end fun let in have intro exact
    compute rewrite induction cases arith absurd at Type if then else`)},
  lcore: {line:"--", kw:words("data let Type Level")},
  c: {line:"//", block:["/*","*/"], flat:true, str:true, chr:true, kw:words(`auto break case char const continue default do
    double else enum extern float for goto if inline int long register return short signed sizeof static struct
    switch typedef union unsigned void volatile while bool true false NULL #include #define #ifdef #ifndef #if
    #else #endif #undef`)},
  py: {line:"#", triple:true, str:true, chr:true, kw:words(`and as assert break class continue def del elif else except
    finally for from global if import in is lambda None nonlocal not or pass raise return True False try while with yield`)},
  sh: {line:"#", str:true, chr:true, kw:words("if then else elif fi for in do done case esac while until set exit return export trap")},
  tex: {line:"%", tex:true, kw:new Set()},
  toml: {line:"#", str:true, kw:words("true false")},
};
Object.assign(LANGS, {cub:LANGS.lcore, txt:LANGS.lcore, h:LANGS.c});

function languageOf(name){
  return name === "Makefile" ? LANGS.sh : LANGS[name.split(".").pop()] || {kw:new Set()};
}

function escapeHtml(s){
  return s.replace(/[&<>]/g, c => ({"&":"&amp;","<":"&lt;",">":"&gt;"}[c]));
}

const ID = /[\p{L}_#][\p{L}\p{N}\p{No}_'!?]*/uy, NUM = /[0-9][0-9A-Za-z_]*/y;

function highlight(src, lang){
  const span = (cls, t) => cls ? '<span class="'+cls+'">'+escapeHtml(t)+'</span>' : escapeHtml(t);
  let out = "", i = 0;
  const n = src.length, push = (cls, j) => { out += span(cls, src.slice(i, j)); i = j; };
  const match = re => { re.lastIndex = i; const m = re.exec(src); return m && m[0]; };
  const [open, close] = lang.block || [];
  let inside = false;
  while(i < n){
    const c = src[i];
    if(lang.inside && !inside && src.startsWith(lang.inside, i)){ inside = true; push("t-com", i + lang.inside.length); continue; }
    if(inside && src.startsWith(close, i)){ inside = false; push("t-com", i + close.length); continue; }
    if(open && src.startsWith(open, i)){
      let depth = 1, j = i + 2;
      while(j < n && depth > 0){
        if(src.startsWith(close, j)){ depth--; j += 2; }
        else if(!lang.flat && src.startsWith(open, j)){ depth++; j += 2; }
        else j++;
      }
      push("t-com", j); continue;
    }
    // in a shell script, # begins a comment only at the start of a word
    if(lang.line && src.startsWith(lang.line, i) && (lang.line !== "#" || i === 0 || /\s/.test(src[i-1]))
       && !(lang.tex && src[i-1] === "\\")){
      let j = src.indexOf("\n", i); push("t-com", j < 0 ? n : j); continue;
    }
    if(lang.tex && c === "\\"){
      let j = i + 1; while(j < n && /[A-Za-z]/.test(src[j])) j++;
      push("t-kw", Math.max(j, Math.min(i + 2, n))); continue;
    }
    if(lang.triple && /^("{3}|'{3})/.test(src.slice(i, i+3))){
      const j = src.indexOf(src.slice(i, i+3), i + 3); push("t-str", j < 0 ? n : j + 3); continue;
    }
    if((lang.str && c === '"') || (lang.chr && c === "'")){
      const raw = lang === LANGS.sh && c === "'";
      let j = i + 1;
      while(j < n && src[j] !== c){ if(src[j] === "\\" && !raw) j++; j++; }
      push("t-str", Math.min(j + 1, n)); continue;
    }
    let w = match(ID);
    if(w){
      if(w[0] === "#" && !lang.kw.has(w)) w = "#";
      push(lang.kw.has(w) ? "t-kw" : /^\p{Lu}/u.test(w) && !lang.tex ? "t-typ" : null, i + w.length); continue;
    }
    w = match(NUM);
    if(w){ push("t-num", i + w.length); continue; }
    push("{}[]|".includes(c) ? "t-ref" : "+-*/=<>:,.()→←↔∀∃λ⊢≡∶∧∨¬≤≥≠×⟨⟩·".includes(c) ? "t-pun" : null,
      i + (src.codePointAt(i) > 0xffff ? 2 : 1));
  }
  return out;
}

/* ---- Markdown: what the files here use of it ----------------------------- */
function markdown(src, folder){
  const inline = t => t.split(/(`[^`]*`)/).map((p, k) => k % 2 ? "<code>" + escapeHtml(p.slice(1, -1)) + "</code>" :
    escapeHtml(p)).join("\u0000")
    .replace(/\[([^\]]*)\]\(([^)\s]+)\)/g, (_, label, to) => {
      const outside = /^[a-z]+:/.test(to);
      const parts = folder ? folder.split("/") : [];
      for(const q of to.split("/")) if(q === "..") parts.pop(); else if(q !== ".") parts.push(q);
      const path = parts.join("/"), here = FILES.some(f => f.path === path);
      const href = outside ? to : here ? "#" + path : "../" + path;
      return '<a href="' + href.replace(/"/g, "%22") + '">' + label + "</a>";
    })
    .replace(/\*\*([^*]+)\*\*/g, "<b>$1</b>").replace(/(^|[\s(>\u0000])\*([^\s*][^*]*)\*/g, "$1<i>$2</i>")
    .replace(/\u0000/g, "");
  const lines = src.split("\n"), item = /^\s*(-|\d+\.) /;
  let out = "", i = 0;
  while(i < lines.length){
    const l = lines[i], h = l.match(/^(#+) (.*)/);
    if(!l.trim()){ i++; }
    else if(l.trim().startsWith("```")){
      const code = [];
      for(i++; i < lines.length && !lines[i].trim().startsWith("```"); i++) code.push(lines[i]);
      i++; out += "<pre>" + escapeHtml(code.join("\n")) + "</pre>";
    }
    else if(h){ out += "<h"+h[1].length+">" + inline(h[2]) + "</h"+h[1].length+">"; i++; }
    else if(l.startsWith("|")){
      out += "<table>";
      for(let row = 0; i < lines.length && lines[i].startsWith("|"); i++, row++){
        if(row === 1) continue;
        // a | inside `code` does not end a cell
        const cells = lines[i].replace(/`[^`]*`/g, c => c.replace(/\|/g, "\u0001")).split("|").slice(1, -1);
        const cell = row ? "td" : "th";
        out += "<tr>" + cells.map(c => "<"+cell+">" + inline(c.trim().replace(/\u0001/g, "|")) + "</"+cell+">").join("") + "</tr>";
      }
      out += "</table>";
    }
    else if(item.test(l)){
      const tag = /^\s*-/.test(l) ? "ul" : "ol";
      out += "<" + tag + ">";
      while(i < lines.length && item.test(lines[i])){
        let t = lines[i++].replace(item, "");
        while(i < lines.length && /^\s+\S/.test(lines[i]) && !item.test(lines[i])) t += "\n" + lines[i++].trim();
        out += "<li>" + inline(t) + "</li>";
      }
      out += "</" + tag + ">";
    }
    else{
      const text = [];
      while(i < lines.length && lines[i].trim() && !/^(#+ |\||\s*```)/.test(lines[i]) && !item.test(lines[i])) text.push(lines[i++]);
      out += "<p>" + inline(text.join("\n")) + "</p>";
    }
  }
  return out;
}

function render(name, path, text){
  document.getElementById("empty").style.display = "none";
  document.getElementById("curName").textContent = name;
  document.getElementById("curPath").textContent = path;
  const view = document.getElementById("view");
  view.querySelectorAll("pre.code, .doc").forEach(e => e.remove());
  view.scrollTop = 0;
  if(name.endsWith(".md")){
    const doc = document.createElement("div");
    doc.className = "doc"; doc.innerHTML = markdown(text, path.split("/").slice(0, -1).join("/"));
    view.appendChild(doc);
    return;
  }
  const body_src = text.replace(/\n$/, "");
  const lines = body_src.split("\n");
  // Highlight the whole source in one pass (so multi-line (* *) comments stay
  // correct), then place it beside a line-number gutter. Both columns share the
  // same line-height, so numbers line up without splitting the highlighted HTML.
  const highlighted = highlight(body_src, languageOf(name));
  const pre = document.createElement("pre");
  pre.className = "code";
  let gutter = "";
  for(let l = 1; l <= lines.length; l++) gutter += l + "\n";
  const g = document.createElement("span");
  g.className = "ln"; g.textContent = gutter;
  const body = document.createElement("span");
  body.className = "lc"; body.innerHTML = highlighted;
  pre.appendChild(g); pre.appendChild(body);
  view.appendChild(pre);
}

/* ---- Sidebar ------------------------------------------------------------- */
const listEl = document.getElementById("list");
let activeEl = null, current = null;

function buildList(filter){
  listEl.innerHTML = "";
  const f = (filter || "").toLowerCase();
  let lastGroup = null;
  FILES.forEach((file, idx) => {
    if(f && !file.path.toLowerCase().includes(f) && !(f.length > 2 && file.text.toLowerCase().includes(f))) return;
    if(file.group !== lastGroup){
      const g = document.createElement("div");
      g.className = "grp"; g.textContent = file.group;
      listEl.appendChild(g); lastGroup = file.group;
    }
    const el = document.createElement("div");
    el.className = "file"; el.textContent = file.name; el.title = file.path;
    if(file.path === current){ el.classList.add("active"); activeEl = el; }
    el.onclick = () => {
      document.body.classList.remove("files");
      if(activeEl) activeEl.classList.remove("active");
      el.classList.add("active"); activeEl = el;
      current = file.path; history.replaceState(null, "", "#" + encodeURI(file.path));
      render(file.name, file.path, file.text);
    };
    listEl.appendChild(el);
  });
}
buildList("");
document.getElementById("filter").addEventListener("input", e => buildList(e.target.value));

/* ---- Upload + drag/drop -------------------------------------------------- */
function readFile(file){
  const r = new FileReader();
  r.onload = () => {
    if(activeEl){ activeEl.classList.remove("active"); activeEl = null; current = null; }
    render(file.name, "(uploaded) " + file.name, r.result);
  };
  r.readAsText(file);
}
document.getElementById("upload").addEventListener("change", e => {
  if(e.target.files.length) readFile(e.target.files[0]);
});
const drop = document.getElementById("drop");
window.addEventListener("dragover", e => { e.preventDefault(); drop.classList.add("show"); });
window.addEventListener("dragleave", e => { if(e.relatedTarget === null) drop.classList.remove("show"); });
window.addEventListener("drop", e => {
  e.preventDefault(); drop.classList.remove("show");
  const f = e.dataTransfer.files[0];
  if(f) readFile(f);
});

document.getElementById("filesBtn").addEventListener("click", () => document.body.classList.add("files"));

/* ---- Theme --------------------------------------------------------------- */
document.getElementById("themeBtn").addEventListener("click", () => {
  const root = document.documentElement;
  const now = getComputedStyle(root).getPropertyValue("--bg").trim();
  const dark = now === "#15171b" || now === "#15171B";
  root.setAttribute("data-theme", dark ? "light" : "dark");
});

/* Open the file in the address, or README.md. */
function openPath(path){
  const row = [...listEl.querySelectorAll(".file")].find(r => r.title === path);
  if(row){ row.click(); row.scrollIntoView({block:"nearest"}); }
  return row;
}
const wanted = () => decodeURI(location.hash.slice(1));
openPath(wanted()) || openPath("README.md");
window.addEventListener("hashchange", () => openPath(wanted()));
</script>
</body>
</html>
"""


def main(argv):
    files = collect()
    html = build_html(files)
    with open(OUT, "w", encoding="utf-8") as f:
        f.write(html)
    print(f"proofview.html: {len(files)} files, {len(html.encode()) // 1024} KB")
    if "--no-open" not in argv:
        webbrowser.open("file://" + OUT)


if __name__ == "__main__":
    main(sys.argv)
