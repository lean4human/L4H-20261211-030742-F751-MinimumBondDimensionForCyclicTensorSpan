import Mathlib
import Target

private lemma trace_prod_shift_4 {m n : ℕ}
    (A : Fin n → Matrix (Fin m) (Fin m) ℂ) (w : Fin 4 → Fin n) (s : Fin 4) :
    Matrix.trace ((List.ofFn fun i : Fin 4 => A (w (i + s))).prod) =
      Matrix.trace ((List.ofFn fun i : Fin 4 => A (w i)).prod) := by
  fin_cases s
  · simp [List.ofFn_succ]
  · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    change Matrix.trace (A (w 1) * (A (w 2) * (A (w 3) * A (w 0)))) =
      Matrix.trace (A (w 0) * (A (w 1) * (A (w 2) * A (w 3))))
    rw [Matrix.trace_mul_comm (A (w 0)), mul_assoc, mul_assoc]
  · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    change Matrix.trace (A (w 2) * (A (w 3) * (A (w 0) * A (w 1)))) =
      Matrix.trace (A (w 0) * (A (w 1) * (A (w 2) * A (w 3))))
    rw [← mul_assoc (A (w 0)), Matrix.trace_mul_comm (A (w 0) * A (w 1)), mul_assoc]
  · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    change Matrix.trace (A (w 3) * (A (w 0) * (A (w 1) * A (w 2)))) =
      Matrix.trace (A (w 0) * (A (w 1) * (A (w 2) * A (w 3))))
    rw [Matrix.trace_mul_comm (A (w 3)), mul_assoc, mul_assoc]

private lemma sampleRank_le_five_2_4 (m : ℕ) :
    let Word := Fin 4 → Fin 2
    Module.finrank ℚ
      (Submodule.span ℚ
        (Set.range fun (A : Fin 2 → Fin m → Fin m → Fin 5) (w : Word) =>
          Matrix.trace
            ((List.ofFn fun i : Fin 4 =>
              ((fun r c : Fin m => ((A (w i) r c).val : ℚ)) :
                Matrix (Fin m) (Fin m) ℚ)).prod))) ≤ 5 := by
  intro Word
  let cnt : Word → Fin 5 := fun w =>
    ⟨(if w 0 = 1 then 1 else 0) + (if w 1 = 1 then 1 else 0) +
      (if w 2 = 1 then 1 else 0) + (if w 3 = 1 then 1 else 0), by split_ifs <;> omega⟩
  let f : (Fin 5 → ℚ) →ₗ[ℚ] (Word → ℚ) :=
    { toFun := fun g w => g (cnt w)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hle : Submodule.span ℚ
      (Set.range fun (A : Fin 2 → Fin m → Fin m → Fin 5) (w : Word) =>
        Matrix.trace
          ((List.ofFn fun i : Fin 4 =>
            ((fun r c : Fin m => ((A (w i) r c).val : ℚ)) :
              Matrix (Fin m) (Fin m) ℚ)).prod)) ≤ LinearMap.range f := by
    rw [Submodule.span_le]
    rintro _ ⟨A, rfl⟩
    refine ⟨fun k => ∑ r : Fin m, ((A 0 r r).val : ℚ) ^ (4 - k.val) * ((A 1 r r).val : ℚ) ^ k.val, ?_⟩
    funext w
    change (∑ r : Fin m, ((A 0 r r).val : ℚ) ^ (4 - (cnt w).val) * ((A 1 r r).val : ℚ) ^ (cnt w).val) =
      Matrix.trace ((List.ofFn fun i : Fin 4 =>
        ((fun r c : Fin m => ((A (w i) r c).val : ℚ)) : Matrix (Fin m) (Fin m) ℚ)).prod)
    simp only [Matrix.trace, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    change ((A 0 r r).val : ℚ) ^ (4 - (cnt w).val) * ((A 1 r r).val : ℚ) ^ (cnt w).val =
      ((A (w 0) r r).val : ℚ) * (((A (w 1) r r).val : ℚ) *
        (((A (w 2) r r).val : ℚ) * ((A (w 3) r r).val : ℚ)))
    have hw : w = ![w 0, w 1, w 2, w 3] := by
      funext i; fin_cases i <;> rfl
    rw [hw]
    generalize w 0 = h0; generalize w 1 = h1; generalize w 2 = h2; generalize w 3 = h3
    fin_cases h0 <;> fin_cases h1 <;> fin_cases h2 <;> fin_cases h3 <;>
      dsimp only [cnt] <;> norm_num <;> first | exact Or.inl (by ring) | ring
  have h1 := Submodule.finrank_mono hle
  have h2 : Module.finrank ℚ (LinearMap.range f) ≤ Module.finrank ℚ (Fin 5 → ℚ) :=
    LinearMap.finrank_range_le f
  have h3 : Module.finrank ℚ (Fin 5 → ℚ) = 5 := by simp
  omega

private lemma spansCyclic_2_4_at_2 :
    let Word := Fin 4 → Fin 2
    ∀ v : Word → ℂ,
      v ∈ Submodule.span ℂ
        (Set.range fun (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (w : Word) =>
          Matrix.trace ((List.ofFn fun i : Fin 4 => A (w i)).prod)) ↔
        ∀ (w : Word) (s : Fin 4), v (fun i => w (i + s)) = v w := by
  intro Word v
  let phi : (Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) → (Word → ℂ) :=
    fun A w => Matrix.trace ((List.ofFn fun i : Fin 4 => A (w i)).prod)
  let S := Submodule.span ℂ (Set.range phi)
  constructor
  · intro hv w s
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨A, rfl⟩
      exact trace_prod_shift_4 A w s
    | zero => rfl
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]
  · intro hcyc
    let E00 : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 0], ![0, 0]]
    let Z : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 0], ![0, 0]]
    let X : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 1], ![1, 0]]
    let D : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 0], ![0, -1]]
    let A0 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![E00, Z]
    let A1 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![Z, E00]
    let A2 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![E00, X]
    let A3 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![X, D]
    let A4 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![E00, E00]
    let A5 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![E00, ![![2, 0], ![0, 0]]]
    let t0 := phi A0
    let t1 := phi A1
    let t2 := phi A2
    let t3 := phi A3
    let t4 := phi A4
    let t5 := phi A5
    have ht0 : t0 ∈ S := Submodule.subset_span ⟨A0, rfl⟩
    have ht1 : t1 ∈ S := Submodule.subset_span ⟨A1, rfl⟩
    have ht2 : t2 ∈ S := Submodule.subset_span ⟨A2, rfl⟩
    have ht3 : t3 ∈ S := Submodule.subset_span ⟨A3, rfl⟩
    have ht4 : t4 ∈ S := Submodule.subset_span ⟨A4, rfl⟩
    have ht5 : t5 ∈ S := Submodule.subset_span ⟨A5, rfl⟩
    let e0 : Word → ℂ := t0
    let e5 : Word → ℂ := t1
    let e2 : Word → ℂ := t2 - e0 - (2 : ℂ) • e5
    let e3 : Word → ℂ := t2 - e5 - ((2 : ℂ)⁻¹) • t3
    let s14 : Word → ℂ := t4 - e0 - e2 - e3 - e5
    let s14' : Word → ℂ := t5 - e0 - (4 : ℂ) • e2 - (4 : ℂ) • e3 - (16 : ℂ) • e5
    let e4 : Word → ℂ := ((6 : ℂ)⁻¹) • (s14' - (2 : ℂ) • s14)
    let e1 : Word → ℂ := s14 - e4
    have he0 : e0 ∈ S := ht0
    have he5 : e5 ∈ S := ht1
    have he2 : e2 ∈ S := S.sub_mem (S.sub_mem ht2 he0) (S.smul_mem _ he5)
    have he3 : e3 ∈ S := S.sub_mem (S.sub_mem ht2 he5) (S.smul_mem _ ht3)
    have hs14 : s14 ∈ S := S.sub_mem (S.sub_mem (S.sub_mem (S.sub_mem ht4 he0) he2) he3) he5
    have hs14' : s14' ∈ S := S.sub_mem (S.sub_mem (S.sub_mem (S.sub_mem ht5 he0) (S.smul_mem _ he2)) (S.smul_mem _ he3)) (S.smul_mem _ he5)
    have he4 : e4 ∈ S := S.smul_mem _ (S.sub_mem hs14' (S.smul_mem _ hs14))
    have he1 : e1 ∈ S := S.sub_mem hs14 he4
    have hv_eq : v =
        v ![0, 0, 0, 0] • e0 +
        v ![0, 0, 0, 1] • e1 +
        v ![0, 0, 1, 1] • e2 +
        v ![0, 1, 0, 1] • e3 +
        v ![0, 1, 1, 1] • e4 +
        v ![1, 1, 1, 1] • e5 := by
      have hc0010 : v ![0, 0, 1, 0] = v ![0, 0, 0, 1] := by
        convert hcyc ![0, 0, 0, 1] 1 using 2; funext i; fin_cases i <;> rfl
      have hc0100 : v ![0, 1, 0, 0] = v ![0, 0, 0, 1] := by
        convert hcyc ![0, 0, 0, 1] 2 using 2; funext i; fin_cases i <;> rfl
      have hc1000 : v ![1, 0, 0, 0] = v ![0, 0, 0, 1] := by
        convert hcyc ![0, 0, 0, 1] 3 using 2; funext i; fin_cases i <;> rfl
      have hc0110 : v ![0, 1, 1, 0] = v ![0, 0, 1, 1] := by
        convert hcyc ![0, 0, 1, 1] 1 using 2; funext i; fin_cases i <;> rfl
      have hc1100 : v ![1, 1, 0, 0] = v ![0, 0, 1, 1] := by
        convert hcyc ![0, 0, 1, 1] 2 using 2; funext i; fin_cases i <;> rfl
      have hc1001 : v ![1, 0, 0, 1] = v ![0, 0, 1, 1] := by
        convert hcyc ![0, 0, 1, 1] 3 using 2; funext i; fin_cases i <;> rfl
      have hc1010 : v ![1, 0, 1, 0] = v ![0, 1, 0, 1] := by
        convert hcyc ![0, 1, 0, 1] 1 using 2; funext i; fin_cases i <;> rfl
      have hc1110 : v ![1, 1, 1, 0] = v ![0, 1, 1, 1] := by
        convert hcyc ![0, 1, 1, 1] 1 using 2; funext i; fin_cases i <;> rfl
      have hc1101 : v ![1, 1, 0, 1] = v ![0, 1, 1, 1] := by
        convert hcyc ![0, 1, 1, 1] 2 using 2; funext i; fin_cases i <;> rfl
      have hc1011 : v ![1, 0, 1, 1] = v ![0, 1, 1, 1] := by
        convert hcyc ![0, 1, 1, 1] 3 using 2; funext i; fin_cases i <;> rfl
      funext w
      have hw : w = ![w 0, w 1, w 2, w 3] := by
        funext i; fin_cases i <;> rfl
      rw [hw]
      generalize w 0 = h0; generalize w 1 = h1; generalize w 2 = h2; generalize w 3 = h3
      fin_cases h0 <;> fin_cases h1 <;> fin_cases h2 <;> fin_cases h3 <;>
        simp [e0, e1, e2, e3, e4, e5, s14, s14', t0, t1, t2, t3, t4, t5, phi,
          A0, A1, A2, A3, A4, A5, E00, Z, X, D, List.ofFn_succ, Matrix.trace, Matrix.mul_apply,
          Fin.sum_univ_two, hc0010, hc0100, hc1000, hc0110, hc1100, hc1001, hc1010, hc1110, hc1101, hc1011] <;>
        ring
    rw [hv_eq]
    exact S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem
      (S.smul_mem _ he0) (S.smul_mem _ he1)) (S.smul_mem _ he2))
      (S.smul_mem _ he3)) (S.smul_mem _ he4)) (S.smul_mem _ he5)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have h24 := h 2 4 (by omega) (by omega)
  dsimp only at h24
  have hiff := h24.2 2 (by omega)
  have hneck : ((Finset.range 4).sum fun s => 2 ^ Nat.gcd 4 s) / 4 = 6 := by decide
  have hfilter : ((Finset.Ico 1 4).filter fun m =>
      Module.finrank ℚ (Submodule.span ℚ
        (Set.range fun (A : Fin 2 → Fin m → Fin m → Fin 5) (w : Fin 4 → Fin 2) =>
          Matrix.trace
            ((List.ofFn fun i : Fin 4 =>
              ((fun r c : Fin m => ((A (w i) r c).val : ℚ)) :
                Matrix (Fin m) (Fin m) ℚ)).prod))) <
      ((Finset.range 4).sum fun s => 2 ^ Nat.gcd 4 s) / 4) = Finset.Ico 1 4 := by
    rw [Finset.filter_eq_self]
    intro m _
    rw [hneck]
    have hle := sampleRank_le_five_2_4 m
    omega
  have hthresh : 1 + ((Finset.Ico 1 4).filter fun m =>
      Module.finrank ℚ (Submodule.span ℚ
        (Set.range fun (A : Fin 2 → Fin m → Fin m → Fin 5) (w : Fin 4 → Fin 2) =>
          Matrix.trace
            ((List.ofFn fun i : Fin 4 =>
              ((fun r c : Fin m => ((A (w i) r c).val : ℚ)) :
                Matrix (Fin m) (Fin m) ℚ)).prod))) <
      ((Finset.range 4).sum fun s => 2 ^ Nat.gcd 4 s) / 4).card = 4 := by
    rw [hfilter]
    decide
  rw [hthresh] at hiff
  have h2le : 4 ≤ 2 := hiff.mp spansCyclic_2_4_at_2
  omega
