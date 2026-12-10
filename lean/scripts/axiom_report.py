"""Regenerate AxiomCheck.lean from every theorem in Agree/ and print a constructive/classical report.

Usage (from lean/):  python -I scripts/axiom_report.py
Requires `lake` on PATH. A theorem is reported 'constructive' if it uses no Classical.choice.
(propext and Quot.sound are part of Lean's standard logic and do not by themselves make a proof
non-constructive in the sense used in the notes.)

Names are fully qualified by tracking `namespace`/`end` lines, and results are matched by name.
The script fails (exit 1) if any theorem uses sorryAx or a non-standard axiom, if any theorem
found in the sources has no result, or if Lean reports an error. (Stage 32: an earlier version
paired results with names by position and silently skipped theorems in nested namespaces.)
"""
import io, os, re, subprocess, sys

names = []  # (file, short name, qualified name)
for fn in sorted(os.listdir('Agree')):
    if not fn.endswith('.lean'):
        continue
    stack = []
    for line in io.open(os.path.join('Agree', fn), encoding='utf-8').read().splitlines():
        m = re.match(r'^namespace\s+(\S+)', line)
        if m:
            stack.append(m.group(1)); continue
        m = re.match(r'^end\s+(\S+)\s*$', line)
        if m and stack and stack[-1] == m.group(1):
            stack.pop(); continue
        m = re.match(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|nonrec)\s+)*(?:theorem|lemma)\s+([^\s({\[:]+)', line)
        if m:
            names.append((fn, m.group(1), '.'.join(stack + [m.group(1)])))

src = 'import Agree\n' + ''.join('#print axioms %s\n' % q for _, _, q in names)
io.open('AxiomCheck.lean', 'w', encoding='utf-8', newline='\n').write(src)
proc = subprocess.run(['lake', 'env', 'lean', 'AxiomCheck.lean'], capture_output=True, text=True, encoding='utf-8')
out = proc.stdout + proc.stderr

results = {}
for m in re.finditer(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out, re.M | re.S):
    results[m.group(1)] = [a.strip() for a in m.group(2).split(',')] if m.group(2) else []

bad = 0
for fn, n, q in names:
    if q not in results:
        bad += 1
        print('%-16s %-44s MISSING' % (fn, n))
        continue
    ax = results[q]
    extra = [a for a in ax if a not in ('propext', 'Classical.choice', 'Quot.sound')]
    if 'sorryAx' in ax or extra:
        bad += 1
    kind = 'classical' if 'Classical.choice' in ax else 'constructive'
    print('%-16s %-44s %-12s %s' % (fn, n, kind, ', '.join(ax) or '(none)'))
errors = [l for l in out.splitlines() if 'error' in l]
# Stage 36: also scan the sources, so a `sorry` in a definition, or an added axiom, cannot pass.
for fn in sorted(os.listdir('Agree')):
    if fn.endswith('.lean'):
        for k, line in enumerate(io.open(os.path.join('Agree', fn), encoding='utf-8').read().splitlines(), 1):
            code = line.split('--')[0]
            if re.search(r'\bsorry\b|\badmit\b', code) or re.match(r'^\s*axiom\s', code):
                errors.append('%s:%d: forbidden token: %s' % (fn, k, line.strip()))
for l in errors:
    print('LEAN:', l)
print('\n%d theorems; %d with sorry, non-standard axioms or missing; %d Lean errors' % (len(names), bad, len(errors)))
sys.exit(1 if bad or errors else 0)
