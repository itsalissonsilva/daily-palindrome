"""Build the consolidated manuscript from the chapter sources or verify the saved copy."""
from pathlib import Path
import argparse
import re

ROOT = Path(__file__).resolve().parent
chapters = ('CLASSIFICATION', 'RETURN_ALGEBRA_EXTENSION', 'GROWTH',
            'TEMPORAL_COMPLEXITY', 'INFORMATION_TRANSPORT', 'DECIDABILITY_FRONTIER',
            'INVOLUTION', 'CERTIFICATE_HIERARCHY', 'COLLATZ_CLASSIFICATION',
            'REVERSE_ADD_CLASSIFICATION', 'ATLAS', 'LITERATURE')


def read(stem):
    return (ROOT/(stem+'.md')).read_text(encoding='utf-8').strip()


def document():
    toc = ['## Contents']
    body = []
    for i, stem in enumerate(chapters, 1):
        heading, content = read(stem).split('\n', 1)
        assert heading.startswith('# ')
        title = heading[2:]
        toc.append(f'{i}. [{title}](#chapter-{i})')
        content = content.strip()
        if content.startswith('[') and ' · ' in content.splitlines()[0]:
            content = content.split('\n', 1)[1].strip()
        content = re.sub(r'^(##+)( )', r'#\1\2', content, flags=re.M)
        for j, name in enumerate(chapters, 1):
            content = content.replace(']('+name+'.md)', f'](#chapter-{j})')
        body.append(f'<a id="chapter-{i}"></a>\n\n## {i}. {title}\n\n'+content)
    return '\n\n'.join([read('INTRODUCTION'), '\n'.join(toc), *body])+'\n'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    target = ROOT/'MANUSCRIPT.md'
    full = document()
    if args.write:
        target.write_text(full, encoding='utf-8')
    if full != read('MANUSCRIPT')+'\n':
        raise SystemExit('The manuscript differs from its chapter sources.')
    ids = set(re.findall(r'<a id="([^"]+)">', full))
    for link in re.findall(r'\]\(([^)]+)\)', full):
        if link.startswith('#'):
            if link[1:] not in ids:
                raise ValueError(link)
        elif '://' not in link and not (ROOT/link.split('#')[0]).is_file():
            raise FileNotFoundError(link)
    print('Manuscript matches', len(chapters), 'chapters and the introduction.')


if __name__ == '__main__':
    main()
