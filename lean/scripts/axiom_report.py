"""Regenerate AxiomCheck.lean from every theorem in Agree/ and print a constructive/classical report.

Usage (from lean/):  python -I scripts/axiom_report.py
Requires `lake` on PATH. A theorem is reported 'constructive' if it uses no Classical.choice.
(propext and Quot.sound are part of Lean's standard logic and do not by themselves make a proof
non-constructive in the sense used in the notes.)
"""
import io, os, re, subprocess, sys

names = []
for fn in sorted(os.listdir('Agree')):
    if fn.endswith('.lean'):
        for m in re.finditer(r'^(?:theorem|lemma)\s+([^\s({\[:]+)', io.open(os.path.join('Agree', fn), encoding='utf-8').read(), re.M):
            names.append((fn, m.group(1)))
src = 'import Agree\nopen Agree\n' + ''.join('#print axioms %s\n' % n for _, n in names)
io.open('AxiomCheck.lean', 'w', encoding='utf-8', newline='\n').write(src)
out = subprocess.run(['lake', 'env', 'lean', 'AxiomCheck.lean'], capture_output=True, text=True, encoding='utf-8').stdout
bad = 0
for (fn, n), line in zip(names, [l for l in out.splitlines() if l.startswith("'")]):
    ax = re.findall(r'\[(.*)\]', line)
    ax = [a.strip() for a in ax[0].split(',')] if ax else []
    extra = [a for a in ax if a not in ('propext', 'Classical.choice', 'Quot.sound')]
    if 'sorryAx' in ax or extra:
        bad += 1
    kind = 'classical' if 'Classical.choice' in ax else 'constructive'
    print('%-16s %-44s %-12s %s' % (fn, n, kind, ', '.join(ax) or '(none)'))
print('\n%d theorems; %d with sorry or non-standard axioms' % (len(names), bad))
sys.exit(1 if bad else 0)
