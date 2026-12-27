import SingleLevel
open Lean Elab Command
elab "#project_axioms" : command => do
  let env ← getEnv
  let ok : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  let mut mods : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for mn in env.header.moduleNames, md in env.header.moduleData do
    if mn.getRoot == `SingleLevel then
      mods := mods + 1
      for c in md.constNames do
        match env.find? c with
        | some (ConstantInfo.thmInfo _) =>
          n := n + 1
          let ax ← liftCoreM (collectAxioms c)
          if ax.any (fun a => !ok.contains a) then bad := bad.push (c, ax)
        | some (ConstantInfo.axiomInfo _) => bad := bad.push (c, #[c])
        | _ => pure ()
  logInfo m!"{mods} modules, {n} theorems checked, {bad.size} with other axioms: {bad.toList}"
#project_axioms
