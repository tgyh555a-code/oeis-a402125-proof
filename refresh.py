"""Public index refresh. This performs read-only requests without credentials."""
import datetime as dt
import gzip
import hashlib
import json
import time
from pathlib import Path
from urllib.parse import urlencode
from urllib.request import Request, urlopen
from concurrent.futures import ThreadPoolExecutor
from xml.etree import ElementTree as ET

ROOT = Path(__file__).resolve().parent


def url(site, **fields):
    return site+"?"+urlencode(fields)


def links():
    def gh(kind, text):
        return url("https://api.github.com/search/"+kind, q=text, per_page=50)
    def datacite(q):
        return url("https://api.datacite.org/dois",query=q,**{"page[size]":75})
    def arxiv(q):
        return url("https://export.arxiv.org/api/query",search_query=q,sortBy="submittedDate",
                   sortOrder="descending",max_results=60)
    period = "2026-12-10..2026-12-14"
    return {
        "entry.txt":url("https://oeis.org/search",q="id:A402125",fmt="text"),
        "history.html":"https://oeis.org/history?seq=A402125",
        "notes.txt":"https://oeis.org/A402125/a402125.txt",
        "notes2.txt":"https://oeis.org/A402446/a402446.txt",
        "gh-id.json":gh("commits","A402125"),
        "gh-recent.json":gh("commits","A402125 committer-date:"+period),
        "gh-repo.json":gh("repositories","A402125 in:name,description,readme fork:true"),
        "gh-issues.json":gh("issues",'"A402125"'),
        "gh-subject.json":gh("repositories",'"infinite deck" "age" "OEIS" in:readme'),
        "gh-constant.json":gh("commits",'"0.399524667"'),
        "gh-title.json":gh("commits",'"throwback" "OEIS" committer-date:'+period),
        "gh-related.json":gh("commits",'"A402446"'),
        "gh-related2.json":gh("commits",'"A402447"'),
        "gh-twice.json":gh("repositories",'A402446 OR A402447 in:name,description,readme fork:true'),
        "gh-twice-age.json":gh("commits",'"0.636251398"'),
        "gh-paper.json":gh("commits",'"first-reading" "deck"'),
        "gh-keywords.json":gh("repositories",'"infinite deck" "reinsertion" in:readme fork:true'),
        "gh-words.json":gh("repositories",'"flashcard" "reinsertion" in:readme'),
        "gh-author.json":gh("repositories",'"Ferudun" "deck" in:readme'),
        "dc-id.json":datacite('"A402125" OR "A402446" OR "A402447" OR "0.399524667" OR "0.636251398"'),
        "dc-date.json":datacite('(A402125 OR A402446 OR A268107 OR "throwback sequences" OR "flashcard games" OR "infinite deck") AND created:[2026-12-10 TO 2026-12-14]'),
        "dc-extra.json":datacite('creators.name:"Ferudun, Alper" OR "age-dependent reinsertion"'),
        "dc-topic.json":datacite('"throwback sequences" OR "flashcard games"'),
        "ax-id.xml":arxiv('all:A402125 OR all:A402446 OR all:A402447 OR all:"0.636251398" OR all:"0.399524667" OR all:"flashcard games" OR all:"throwback sequences"'),
        "ax-date.xml":arxiv('(all:"infinite deck" OR all:"card deck" OR all:"flashcard" OR all:A402125 OR all:"spaced repetition") AND submittedDate:[202612101600 TO 202612140659]'),
        "ax-topic.xml":arxiv('all:"infinite deck" OR all:"age-dependent reinsertion" OR all:"Alper Ferudun"'),
        "cross.json":url("https://api.crossref.org/works",**{"query.bibliographic":"A402125","rows":20}),
        "openaire.json":url("https://api.openaire.eu/search/publications",keywords="A402125",format="json"),
        "openalex.json":url("https://api.openalex.org/works",search='A402125 OR "flashcard games"',**{"per-page":50,"select":"id,title,doi,publication_date"}),
        "zenodo.json":url("https://zenodo.org/api/records",q='A402125 OR A402446 OR "0.399524667"')
    }


def summary(name, b):
    if name.startswith("gh-"):
        data = json.loads(b)
        return dict(total=data["total_count"],incomplete=data["incomplete_results"],
                    links=[i["html_url"] for i in data["items"]])
    if name.startswith("dc-"):
        data = json.loads(b)
        return dict(total=data["meta"]["total"],hits=[d["id"] for d in data["data"]])
    if name.startswith("ax-"):
        root = ET.fromstring(b)
        return dict(total=root.findtext("{*}totalResults"),updated=root.findtext("{*}updated"),
                    titles=[x.findtext("{*}title") for x in root.findall("{*}entry")])
    if name=="cross.json":
        return json.loads(b)["message"]["total-results"]
    if name=="openaire.json":
        return json.loads(b)["response"]["header"]["total"]["$"]
    if name=="openalex.json":
        return [r["title"] for r in json.loads(b)["results"]]
    if name=="entry.txt":
        return [s for s in b.decode().splitlines() if s.startswith("%I ") or "Conjecture:" in s]
    return None


def main():
    tz = dt.timezone.utc
    directory = ROOT / dt.datetime.now(tz).strftime("refresh-%Y%m%dT%H%M%SZ")
    directory.mkdir()

    def fetch(pair):
        name,link = pair
        row = dict(name=name,url=link,utc=dt.datetime.now(tz).isoformat())
        try:
            req = Request(link,headers={"User-Agent":"ResearchBibliography/1.0","Accept-Encoding":"gzip"})
            with urlopen(req,timeout=20) as resp:
                b = resp.read()
                if resp.headers.get("Content-Encoding")=="gzip":
                    b = gzip.decompress(b)
                (directory/name).write_bytes(b)
                row.update(status=resp.status,server_date=resp.headers.get("Date"),
                           sha256=hashlib.sha256(b).hexdigest(),size=len(b))
                row["summary"] = summary(name,b)
        except Exception as exc:
            row.update(error=str(exc))
        print(name,str(row.get("error",row.get("summary")))[:130],flush=True)
        return row

    pairs = list(links().items())
    with ThreadPoolExecutor(3) as pool:
        rows = list(pool.map(fetch, (p for p in pairs if not p[0].startswith("ax-"))))
    for pair in pairs:
        if pair[0].startswith("ax-"):
            time.sleep(3.2)
            rows.append(fetch(pair))
    (directory/"manifest.json").write_text(json.dumps(rows,ensure_ascii=False,indent=2),encoding="utf8")
    print(directory)


if __name__=="__main__":
    main()
