import Mathlib

open scoped Matrix

def wishpool_target_prop : Prop :=
  ∀ n d : ℕ, 0 < n → 0 < d →
    let Word := Fin d → Fin n
    let spansCyclic := fun m : ℕ =>
      ∀ v : Word → ℂ,
        v ∈ Submodule.span ℂ
          (Set.range fun (A : Fin n → Matrix (Fin m) (Fin m) ℂ) (w : Word) =>
            Matrix.trace ((List.ofFn fun i : Fin d => A (w i)).prod)) ↔
          ∀ (w : Word) (s : Fin d), v (fun i => w (i + s)) = v w
    let sampleRank := fun m : ℕ =>
      Module.finrank ℚ (Submodule.span ℚ
        (Set.range fun (A : Fin n → Fin m → Fin m → Fin (d + 1)) (w : Word) =>
          Matrix.trace
            ((List.ofFn fun i : Fin d =>
              ((fun r c : Fin m => ((A (w i) r c).val : ℚ)) :
                Matrix (Fin m) (Fin m) ℚ)).prod)))
    let necklaceCount := ((Finset.range d).sum fun s => n ^ Nat.gcd d s) / d
    let threshold := 1 + ((Finset.Ico 1 d).filter fun m => sampleRank m < necklaceCount).card
    IsLeast {m : ℕ | 0 < m ∧ spansCyclic m} threshold ∧
      ∀ m : ℕ, 0 < m → (spansCyclic m ↔ threshold ≤ m)
