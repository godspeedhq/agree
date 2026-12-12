"""Layer check for the AGREE Lean development (stage 68).

Each module is assigned a layer. A module may import only modules of the same or a lower layer.
This checks imports only. It cannot detect a module that re-introduces a primitive without
importing anything (74.REV1): layer assignment is a judgement recorded in notes/68 and notes/74.
Run from lean/:  python -I scripts/layer_check.py
"""
import pathlib, re, sys

LAYERS = {
    0: ("foundational", ["Kernel", "Knowledge", "Profiles", "Gluing", "Tree", "Primitives", "Chains"]),
    1: ("derived", ["Common", "Belief", "Roles", "Identity", "Deference", "Boundaries",
                    "Outcome", "Cyclic", "Embedding", "Infinite", "Limits", "NeutralRules", "Escape"]),
    2: ("optional extension", ["Commitment", "Normative", "Trust", "Obligation", "Threshold", "Reputation", "ObligationFamilies",
                              "Restraint", "Persons", "Indwelling", "ReductiveTN", "Intervene", "Persistence", "WillShape", "PrimarySense", "Reconceive", "UnityLink", "Directed", "Collective", "JointWill", "Hohfeld", "Powers", "WillOrders", "Abide"]),
    3: ("specialised model", ["Messenger", "PBelief", "Perfections", "Levels", "Senses", "Direction",
                              "Source", "Witness", "Freedoms", "Unformed"]),
    4: ("integration (Lean only; not the notes' layer 4, which is philosophy)", ["Bridges", "TreeBridge", "Consolidate", "Unify", "Challenge", "BindingNorm", "AgreementLayers", "Scales", "OutcomeSpace", "AttitudeBond", "StrongAgreement", "Readings", "ValidityConditions", "Membership", "ValidityAgency", "MembershipMatrix"]),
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
