# e2 trusted-diff count: per file of a patch (argv[1]), lines added/removed split into code and comment/blank lines; with argv[2]=y1 the lines naming Y1_ switches are listed and counted apart (they are switch noise; the clean d1 lines that replace them are counted by hand in the report).
import sys, re
p = open(sys.argv[1], encoding="utf-8", errors="replace").read().splitlines()
y1 = len(sys.argv) > 2 and sys.argv[2] == "y1"
cur = None; st = {}
for l in p:
    if l.startswith("diff --git"):
        cur = l.split(" b/")[-1]; st[cur] = dict(add_code=0, add_cmt=0, del_code=0, del_cmt=0, y1=[])
    elif cur and (l.startswith("+") or l.startswith("-")) and not l.startswith("+++") and not l.startswith("---"):
        body = l[1:].strip(); side = "add" if l[0] == "+" else "del"
        kind = "cmt" if (body == "" or body.startswith("//")) else "code"
        if y1 and l[0] == "+" and "Y1_" in l:
            st[cur]["y1"].append(body[:110]); continue
        st[cur][f"{side}_{kind}"] += 1
for f, s in st.items():
    print(f, {k: v for k, v in s.items() if k != "y1"})
    for x in s["y1"]: print("   Y1 line:", x)
