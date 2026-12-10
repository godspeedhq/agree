"""Layer check for the AGREE Lean development (stage 68).

Each module is assigned a layer. A module may import only modules of the same or a lower layer.
Run from lean/:  python -I scripts/layer_check.py
"""
import pathlib, re, sys

LAYERS = {
    0: ("foundational", ["Kernel", "Knowledge", "Profiles", "Gluing", "Tree", "Primitives"]),
    1: ("derived", ["Common", "Belief", "Roles", "Identity", "Deference", "Boundaries", "Restraint",
                    "Outcome", "Cyclic", "Embedding", "Infinite", "Limits", "Persons", "Unformed", "Chains"]),
    2: ("optional extension", ["Commitment", "Normative", "Trust", "Obligation", "Threshold", "Reputation", "ObligationFamilies"]),
    3: ("specialised model", ["Messenger", "PBelief", "Perfections", "Levels", "Senses", "Direction",
                              "Source", "Witness", "Freedoms"]),
    4: ("integration", ["Bridges"]),
}

def main() -> int:
    layer_of = {m: k for k, (_, ms) in LAYERS.items() for m in ms}
    root = pathlib.Path("Agree")
    files = sorted(p.stem for p in root.glob("*.lean"))
    errors = []
    unassigned = [f for f in files if f not in layer_of]
    for f in unassigned:
        errors.append(f"{f}: not assigned to a layer")
    for f in files:
        if f not in layer_of:
            continue
        text = (root / f"{f}.lean").read_text(encoding="utf-8")
        for dep in re.findall(r"^import Agree\.(\w+)", text, re.M):
            if dep not in layer_of:
                errors.append(f"{f} imports unassigned module {dep}")
            elif layer_of[dep] > layer_of[f]:
                errors.append(f"{f} (layer {layer_of[f]}) imports {dep} (layer {layer_of[dep]})")
    for k, (name, ms) in LAYERS.items():
        present = [m for m in ms if m in files]
        print(f"layer {k} ({name}): {', '.join(present)}")
    if errors:
        print("\n".join(errors))
        return 1
    print(f"{len(files)} modules; no module imports from a higher layer")
    return 0

if __name__ == "__main__":
    sys.exit(main())
