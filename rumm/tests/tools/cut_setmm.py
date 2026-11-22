"""Cuts set.mm after the theorem LABEL, for a small test database.

    python3 cut_setmm.py <set.mm> <LABEL> <out.mm>

Keeps every statement of set.mm up to the end of LABEL's $p, then of the rest only the
declarations and syntax ($c $v $f, the $a which are not of |-, the ${ $} scopes), which
metamath-knife's grammar needs: set.mm declares some variables globally only later, and its
`$j type_conversions` hint (setvar as class) comes much later. Comments are dropped, except the
$j ones (grammar hints)."""
import re, sys

src, label, dst = sys.argv[1:]
txt = open(src, encoding='utf8').read()
tok = re.compile(r'\S+')
end = re.compile(r'(?<!\S)\$\.(?!\S)')
out = []
i = 0; lab = None; after = False; kept = dropped = 0
while True:
    m = tok.search(txt, i)
    if not m:
        break
    t = m.group(); i = m.end()
    if t == '$(':
        k = txt.find('$)', i)
        if txt[i:k].split()[:1] == ['$j']:
            out.append('$(' + txt[i:k] + '$)\n')
        i = k + 2
        continue
    if t in ('${', '$}'):
        out.append(t + '\n')
        continue
    if t in ('$c', '$v', '$f', '$e', '$a', '$p', '$d'):
        k = end.search(txt, i)
        body = txt[i:k.start()].split()
        i = k.end()
        keep = not after or t in ('$c', '$v', '$f') or (t == '$a' and body[0] != '|-')
        if keep:
            out.append((lab + ' ' if lab else '') + t + ' ' + ' '.join(body) + ' $.\n')
            kept += 1
        else:
            dropped += 1
        if t == '$p' and lab == label:
            after = True
        lab = None
        continue
    lab = t
assert after, label + ' not found'
open(dst, 'w', encoding='utf8').write(''.join(out))
print('kept', kept, 'statements, dropped', dropped)
