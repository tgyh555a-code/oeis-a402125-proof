"""Check the saved snapshots locally. No network calls."""
import hashlib
import json
from xml.etree import ElementTree as ET
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "sources"
REFRESH = ROOT / "refresh-20261213T120725Z"
LATEST = ROOT / "refresh-20261213T123043Z"


def read(p):
    return json.loads(p.read_bytes())


def snapshots():
    for index in ("screen","check","audit","recheck","extra","closing"):
        for row in read(ROOT / (index+".json")):
            if row.get("sha256"):
                yield SRC/row["name"],row
    for directory in (REFRESH, LATEST):
        for row in read(directory/"manifest.json"):
            if row.get("sha256"):
                yield directory/row["name"],row


def run():
    n = 0
    for filename, row in snapshots():
        if filename == SRC/"throwback.pdf" and not filename.exists():
            print("The journal PDF is omitted from the archive. Its hash is in recheck.json.")
            continue
        if hashlib.sha256(filename.read_bytes()).hexdigest()!=row["sha256"]:
            raise ValueError(filename)
        n += 1
    for filename in ("A402125-gh","repos","issues","commits","date-repos","date-issues",
                     "final-id","final-repos","github-refresh","github-calendar","closing-git",
                     "closing-repos","closing-issues","closing-window"):
        d = read(SRC / (filename+".json"))
        if d["incomplete_results"] or d["total_count"]!=0:
            raise ValueError(filename)
    if (SRC/"notes.txt").read_bytes()!=(SRC/"oeis-fresh.txt").read_bytes():
        raise ValueError("Original notes differ")
    if "Conjecture: K(t)/t converges." not in (SRC/"A402125.txt").read_text(encoding="utf8"):
        raise ValueError("Conjecture missing")
    if "Nothing proved here resolves this conjecture." not in (SRC/"notes2.txt").read_text(encoding="utf8"):
        raise ValueError("Companion notes differ")
    for filename in ("gh-id","gh-repo","gh-issues","gh-recent","gh-constant","gh-twice-age"):
        d = read(LATEST/(filename+".json"))
        if d["incomplete_results"] or d["total_count"]!=0:
            raise ValueError(filename)
    for name,prev in (("entry.txt","A402125.txt"),("notes.txt","notes.txt"),("notes2.txt","notes2.txt")):
        if (LATEST/name).read_bytes()!=(SRC/prev).read_bytes():
            raise ValueError(name)
    for filename,count in (("ax-id.xml",1),("ax-date.xml",0),("ax-topic.xml",9)):
        root = ET.parse(LATEST/filename)
        if int(root.findtext("{*}totalResults"))!=count or len(root.findall("{*}entry"))!=count:
            raise ValueError(filename)
        if count==1 and root.findtext("{*}entry/{*}title").lower()!="flashcard games":
            raise ValueError("Unexpected title")
    if [read(LATEST/"dc-id.json")["meta"]["total"],read(LATEST/"cross.json")["message"]["total-results"],
        read(SRC/"closing-openalex.json")["meta"]["count"],
        int(read(LATEST/"openaire.json")["response"]["header"]["total"]["$"])] != [0,0,0,0]:
        raise ValueError("Unexpected index counts")
    alper = read(SRC/"dc-alper.json")
    if len(alper["data"]) != alper["meta"]["total"]:
        raise ValueError("Incomplete title list")
    print(f"{n} response hashes verified, {len(alper['data'])} author-query records.")
    print("This establishes consistency of the snapshots only.")


if __name__=="__main__":
    run()
