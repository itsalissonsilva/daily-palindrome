"""Build the public chronology and the separate working index from local records."""
from collections import defaultdict
from datetime import date, datetime
from html import escape
from pathlib import Path
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SITE = ROOT / 'site'
notes = json.loads((HERE / 'chronology.json').read_text(encoding='utf8'))
archive = json.loads((SITE / 'dispatches.json').read_text(encoding='utf-8-sig'))
rows = defaultdict(list)
local = defaultdict(list)
subjects = {}
linked = set()
vmap = {v['volume']:v for v in archive if v['kind']=='volume'}


def add(key, day, kind, title, tag, label='', body='', links='', tags=''):
    display = date.fromisoformat(day).strftime('%d %b %Y').lstrip('0')
    extra = f'<p>{escape(body)}</p>' if body else ''
    info = f'<p class="sources">Related {links}</p>' if links else ''
    ref = '#' + key if kind=='note' else '/#post/' + key
    byline = f'<span class="status">{escape(label)}</span>' if label else ''
    html = f"""<article id="{key}" data-kind="{kind}" data-day="{day}" data-tags="{escape(tags)}">
<div><time datetime="{day}">{display}</time><div class="meta">{escape(tag)}</div>{byline}</div>
<div class="{'content' if body else 'entry'}"><h3><a href="{ref}">{escape(title)}</a></h3>{extra}{info}</div></article>"""
    rows[day].append(html)


for v in sorted(archive,key=lambda x:(x['date'],x['volume'] or 0)):
    filename = v['filename']
    assert re.fullmatch(r'(?:volume_\d+|launch|weekly_outlook)_\d{4}-\d{2}-\d{2}\.md', filename)
    source = (SITE / 'articles' / filename).read_text(encoding='utf-8-sig')
    matches = re.findall(r'\| `([^`]+)` \| (.*?) \|',source)
    name = v['title']
    ids = ', '.join(m[0] for m in matches)
    label = v['label']
    if v['kind']=='volume':
        name = ' · '.join(m[1] for m in matches) if matches else 'Palindromic squares and additive decomposition'
        if len(matches)>1 and v['volume']==3:
            name = 'Divisibility by 11 for decimal palindromes of even width'
        if v['volume']==86:
            name = 'How a persistent energy inequality would exclude palindromes from 196'
    elif v['kind']=='launch':
        name = 'The first research roadmap'
    else:
        name = 'Weekly outlook for ' + date.fromisoformat(v['date']).strftime('%d %B').lstrip('0')
    if v['volume']:
        subjects[v['volume']] = ids
    add(filename,v['date'],'volume' if v['volume'] else 'other',name,label,
        ' · '.join(filter(None,[v['status'],ids])),tags=' '.join(m[1] for m in matches))
    local[v['date']].append(f"- [{label} · {name}](../site/articles/{filename}) · {v['status']} {ids}".rstrip())


for note in notes:
    refs = []
    for f in note['sources']:
        assert (HERE / (f+'.md')).exists(), f
        linked.add(f)
        refs.append(f'[{f}]({f}.md)')
    volumes = note['volumes']
    links = ' · '.join(f'<a href="/#post/{vmap[i]["filename"]}">Vol. {i}</a>' for i in volumes)
    for i in volumes:
        refs.append(f"[Vol. {i}](../site/articles/{vmap[i]['filename']})")
    day = note['date']
    add(note['id'],day,'note',note['title'],note['tag'],body=note['summary'],links=links,
        tags=' '.join(subjects[i] for i in volumes))
    local[day].append(f"\n### {note['title']}\n\n{note['summary']}\n\n" + ' · '.join(refs))


months = defaultdict(list)
for d in sorted(rows):
    months[d[:7]].extend(rows[d])
options, sections = [],[]
for m,entries in months.items():
    name = date.fromisoformat(m+'-01').strftime('%B %Y')
    options.append(f'<option value="{m}">{name}</option>')
    sections.append(f'<section><h2>{name}</h2>'+ '\n'.join(entries)+'</section>')
build = (HERE / 'chronology.html.in').read_text(encoding='utf8')
build = build.replace('__OPTIONS__',''.join(options)).replace('__ROWS__','\n'.join(sections))
ids = re.findall(r'<article id="([^"]+)"',build)
assert len(set(ids))==len(ids)==len(notes)+len(archive)
assert set(re.findall(r'href="#(note-[^"]+)"',build)) <= set(ids)
assert not any(v in build.lower() for v in ['manuscript', 'file://','c:\\users','agent_results'])
assert not re.search(r'\.(pdf|tex|zip)\b', build, re.I)
out = SITE / 'chronology'
out.mkdir(exist_ok=True)
(out / 'index.html').write_text(build,encoding='utf8')
print('Public record',len(notes),'notes and',len(archive),'archived articles')


start = """# The Daily Palindrome research record

[Public chronology](https://dailypalindrome.net/chronology/) · [Proof dependencies](ghi/README.md) · [Working manuscripts](../manuscripts/README.md)

I have grouped the notes under the dates of the investigations. The links below retain the original proof records and the numerical comparisons that led to later changes of direction. Certification refers to the specific declarations in the corresponding volumes. Cycles 63, 80 and 89 have no published article. The additional notes and manuscript drafts have their own evidence and scope.

Within a date the volumes appear in cycle order. The remaining entries follow the mathematical argument. The archive guides are retrospective. Where the source did not specify a date I used the date of its local record, so a date need not be the date of discovery.
"""
index = [start]
for day in sorted(local):
    index.append('## '+date.fromisoformat(day).strftime('%d %B %Y').lstrip('0')+'\n\n'+'\n'.join(local[day]))
index.append("""## Supporting records

The following files include reviews, preliminary work and research instructions. They are retained here for provenance and do not represent independent proofs. Dates use the dated investigation folder where available, otherwise the local file date.
""")
provenance = []
for p in sorted(HERE.rglob('*.md')):
    name = p.relative_to(HERE).as_posix()
    if name[:-3] in linked or name=='CHRONOLOGY.md':
        continue
    folder = re.search(r'/(2026-\d\d-\d\d)',name)
    day = folder[1] if folder else str(datetime.fromtimestamp(p.stat().st_mtime).date())
    provenance.append(f'- {day} · [{name}]({name})')
index.append('\n'.join(sorted(provenance)))
(HERE / 'CHRONOLOGY.md').write_text('\n\n'.join(index)+'\n',encoding='utf8')
print('Local record',len(linked),'associated documents and',len(provenance),'supplementary records')
print([s for s in provenance if 'agent_results/' not in s])
