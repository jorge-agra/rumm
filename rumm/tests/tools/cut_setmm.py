"""Cuts set.mm after the theorem LABEL, for a small test database.

    python3 cut_setmm.py <set.mm> <LABEL> <out.mm>

Keeps every statement of set.mm up to the end of LABEL's $p, then of the rest only the
declarations and syntax ($c $v $f, the $a which are not of |-, the ${ $} scopes), which
metamath-knife's grammar needs: set.mm declares some variables globally only later, and its
`$j type_conversions` hint (setvar as class) comes much later. Comments are dropped, except the
$j ones (grammar hints). A scope left empty (all its statements dropped) is dropped too.

    python3 cut_setmm.py --prune <file.mm>

Drops the empty scopes of a cut database in place.

    python3 cut_setmm.py --for <script.rmm> <file.mm> <out.mm>

Keeps of a cut database what a script needs: the assertions it names (`~label`), the syntax of
their formulas and of the script's, and the $c $v $f $e $d $j these use. Proofs become `?`. The
script must not use `find`, which looks at every statement."""
import re, sys

def statements(text):
    """The statements of a database, as (label, keyword, symbols): `$(` for a $j comment, `${` and
    `$}` for the scopes."""
    found = []; label = None; tokens = iter(text.split())
    for t in tokens:
        if t == '$(':
            body = []
            for t in tokens:
                if t == '$)':
                    break
                body.append(t)
            if body[:1] == ['$j']:
                found.append((None, '$(', body))
        elif t in ('${', '$}'):
            found.append((None, t, []))
        elif t in ('$c', '$v', '$f', '$e', '$a', '$p', '$d'):
            body = []
            for t2 in tokens:
                if t2 == '$.':
                    break
                body.append(t2)
            if t == '$p':
                body = body[:body.index('$=')]
            found.append((label, t, body)); label = None
        else:
            label = t
    return found

def cut_for(script, text):
    """The lines of the database `text` which `script` needs."""
    script = re.sub(r'//[^\n]*', '', script)
    wanted = set(re.findall(r'~([A-Za-z0-9._-]+)', script))
    found = statements(text)
    constants = {c for _, k, body in found if k == '$c' for c in body}
    # Each scope as the list of what is in it, so that an $e goes with its assertion.
    root = []; stack = [root]
    for st in found:
        if st[1] == '${':
            scope = []; stack[-1].append(scope); stack.append(scope)
        elif st[1] == '$}':
            stack.pop()
        else:
            stack[-1].append(st)
    used = {t for formula in re.findall(r'\$ (.*?) \$', script, re.S) for t in formula.split()}
    def asserted(scope, hyps):
        """The symbols of the wanted assertions of a scope, and of their hypotheses."""
        hyps = list(hyps)
        for st in scope:
            if isinstance(st, list):
                asserted(st, hyps)
            elif st[1] == '$e':
                hyps.append(st[2])
            elif st[1] in ('$a', '$p') and st[2][0] == '|-' and st[0] in wanted:
                used.update(st[2]); used.update(*hyps)
    asserted(root, [])
    # A syntax axiom is needed when the formulas use all its constants. Its variables are then
    # used too, but it brings no other constant in.
    syntax = [st for st in found if st[1] == '$a' and st[2][0] != '|-']
    kept_syntax = {st[0] for st in syntax if {t for t in st[2][1:] if t in constants} <= used}
    for st in syntax:
        if st[0] in kept_syntax or st[0] in wanted:
            used.update(st[2])
    used.update(st[2][0] for st in found if st[1] == '$f' and st[2][1] in used)
    def lines(scope):
        out = []; holds = False
        for st in scope:
            if isinstance(st, list):
                inner, inner_holds = lines(st)
                if inner_holds:
                    out += ['${\n'] + inner + ['$}\n']; holds = True
                continue
            label, keyword, body = st
            if keyword == '$(':
                # The grammar hints only: what $j says of theorems is not for a test database.
                hints = [h.strip() for h in re.split(r';(?:\s|$)', ' '.join(body[1:])) if h.strip()]
                hints = [h for h in hints if h.split()[0] in ('syntax', 'type_conversions', 'bound', 'unambiguous')
                         and (not h.startswith(('syntax', 'bound')) or all(t in used for t in re.findall(r"'([^']*)'", h)))]
                if hints:
                    out.append('$( $j ' + ' '.join(h + ';' for h in hints) + ' $)\n')
                continue
            if keyword in ('$c', '$v', '$d'):
                body = [t for t in body if t in used]
                keep = len(body) >= (2 if keyword == '$d' else 1)
            elif keyword == '$f':
                keep = body[1] in used
            elif keyword == '$e':
                keep = True
            else:
                keep = label in wanted or (body[0] != '|-' and label in kept_syntax)
                holds = holds or keep
            if keep:
                proof = ' $= ?' if keyword == '$p' else ''
                out.append((label + ' ' if label else '') + keyword + ' ' + ' '.join(body) + proof + ' $.\n')
        return out, holds
    return lines(root)[0]

def prune(lines):
    """`lines` without the scopes holding nothing (`${` then `$}`, nested ones included)."""
    kept = []
    for line in lines:
        if line.strip() == '$}' and kept and kept[-1].strip() == '${':
            kept.pop()
        else:
            kept.append(line)
    return kept

if sys.argv[1] == '--prune':
    path = sys.argv[2]
    lines = open(path, encoding='utf8').read().splitlines(keepends=True)
    pruned = prune(lines)
    open(path, 'w', encoding='utf8').write(''.join(pruned))
    print('dropped', (len(lines) - len(pruned)) // 2, 'empty scopes')
    sys.exit()

if sys.argv[1] == '--for':
    script, src, dst = sys.argv[2:]
    kept = cut_for(open(script, encoding='utf8').read(), open(src, encoding='utf8').read())
    open(dst, 'w', encoding='utf8').write(''.join(kept))
    print('kept', len(kept), 'lines')
    sys.exit()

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
open(dst, 'w', encoding='utf8').write(''.join(prune(out)))
print('kept', kept, 'statements, dropped', dropped)
