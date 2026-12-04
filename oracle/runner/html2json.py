"""Convert a RunCql.java HTML page into JSON: raw tables (IDs kept), type algebras, errors.

Shape: {"error": [lines]|null,
        "instances": {inst: {entity: {"columns": [...], "rows": [[...]], "count": n}}},
        "talg": {inst: "text"}, "commands": {name: [lines]}}
Row IDs are CQL's generated IDs (not canonical); compare.py matches up to renaming.
"""
import json
import sys
from html.parser import HTMLParser


class P(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.out = {"error": None, "instances": {}, "talg": {}, "commands": {}}
        self.sec = None
        self.text = ""
        self.caption = ""
        self.table = None
        self.row = None
        self.h4 = None

    def handle_starttag(self, tag, attrs):
        if tag in ("h3", "h4", "pre", "caption", "th", "td"):
            self.text = ""
        elif tag == "table":
            self.table = {"columns": [], "rows": []}
        elif tag == "tr":
            self.row = []

    def handle_endtag(self, tag):
        t = self.text
        if tag == "h3":
            kind, _, name = t.strip().partition(" ")
            self.sec = (kind, name)
            self.h4 = None
        elif tag == "h4":
            self.h4 = t.strip()
        elif tag == "pre" and self.sec:
            kind, name = self.sec
            lines = [ln.rstrip() for ln in t.strip("\n").split("\n")]
            if self.h4 and self.h4.startswith("talg"):
                self.out["talg"][name] = t.strip()
            elif kind == "command":
                self.out["commands"][name] = lines
            elif kind == "error":
                self.out["error"] = lines
        elif tag == "caption":
            self.caption = t.strip()
        elif tag in ("th", "td") and self.row is not None:
            self.row.append(t.strip())
        elif tag == "tr" and self.table is not None and self.row is not None:
            if self.table["columns"]:
                self.table["rows"].append(self.row)
            else:
                self.table["columns"] = self.row
            self.row = None
        elif tag == "table" and self.table is not None and self.sec:
            self.table["rows"].sort()
            self.table["count"] = len(self.table["rows"])
            self.out["instances"].setdefault(self.sec[1], {})[self.caption] = self.table
            self.table = None

    def handle_data(self, data):
        self.text += data


p = P()
p.feed(open(sys.argv[1], encoding="utf-8").read())
with open(sys.argv[2], "w", encoding="utf-8") as fh:
    json.dump(p.out, fh, indent=1)
    fh.write("\n")
