import CannasHarness.CodexAIGCUnnumbered29QuotientTopology
import CannasHarness.CodexAIGCUnnumbered29PhaseSlice
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Continuous Delzant phase normalization on the actual level

Unique complementary lifts give a homeomorphism of the kernel with the
complementary torus, by compactness. Its inverse continuously lifts the
explicit phase `‖zⱼ‖/zⱼ` on the entire complementary-nonzero patch.
-/
set_option autoImplicit false
noncomputable section

namespace CannasHarness.Delzant
open Set Topology
open scoped BigOperators
variable {n d : ℕ}

private abbrev PhaseKernel (v : Fin d → Fin n → ℤ) :=
  {a : Fin d → Circle // torusProjection v a = 1}
private abbrev PhaseComplement (face : Fin n ↪ Fin d) :=
  {j : Fin d // j ∉ Set.range face}

/-- Restriction of the genuine kernel to the complementary torus is a
homeomorphism, by compactness and the already proved unique lift. -/
def ch29KernelComplementHomeomorph (v : Fin d → Fin n → ℤ)
    (face : Fin n ↪ Fin d) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (face i) = b i) : PhaseKernel v ≃ₜ (PhaseComplement face → Circle) := by
  classical
  let res : PhaseKernel v → (PhaseComplement face → Circle) := fun a j ↦ a.1 j
  have hbij : Function.Bijective res := by
    constructor
    · intro a c h
      let u : Fin d → Circle := a.1
      obtain ⟨k, _, hu⟩ := ch29Kernel_existsUnique_complement v face b hb u
      apply Subtype.ext
      have ha := hu a.1 ⟨a.2, fun _ _ ↦ rfl⟩
      have hc := hu c.1 ⟨c.2, fun j hj ↦ (congrFun h ⟨j,hj⟩).symm⟩
      exact ha.trans hc.symm
    · intro t
      let u : Fin d → Circle := fun j ↦ if h : j ∉ Set.range face then t ⟨j,h⟩ else 1
      obtain ⟨k, hk, _⟩ := ch29Kernel_existsUnique_complement v face b hb u
      refine ⟨⟨k,hk.1⟩, ?_⟩
      funext j
      change k j.1 = t j
      rw [hk.2 j j.2]
      simp only [u, dif_pos j.property]
  have hcont : Continuous res :=
    continuous_pi fun j ↦ (continuous_apply j.1).comp continuous_subtype_val
  have hf : Continuous (torusProjection v) := by
    apply continuous_pi
    intro j
    unfold torusProjection
    exact continuous_finset_prod _ (fun i _ ↦ (continuous_apply i).zpow (v i j))
  letI : CompactSpace (PhaseKernel v) :=
    isCompact_iff_compactSpace.mp (isClosed_eq hf continuous_const).isCompact
  let e := Equiv.ofBijective res hbij
  exact Continuous.homeoOfEquivCompactToT2 (f := e) hcont

theorem ch29KernelComplementHomeomorph_apply (v : Fin d → Fin n → ℤ)
    (face : Fin n ↪ Fin d) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (face i) = b i) (a : PhaseKernel v) (j : PhaseComplement face) :
    ch29KernelComplementHomeomorph v face b hb a j = a.1 j := rfl

variable (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) (face : Fin n ↪ Fin d)
local notation "U₀" => ch29NonzeroPhasePatch v bounds face

/-- The explicit inverse phase on the nonvanishing complement. -/
def ch29ComplementInversePhase (z : U₀) (j : PhaseComplement face) : Circle :=
  ⟨((‖z.1.1 j‖ : ℂ) / z.1.1 j),
    mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr (z.2 j j.2))])⟩

theorem ch29ComplementInversePhase_continuous :
    Continuous (ch29ComplementInversePhase v bounds face) := by
  apply continuous_pi
  intro j
  apply Continuous.subtype_mk
  have hc : Continuous (fun z : U₀ ↦ z.1.1 j.1) :=
    (continuous_apply j.1).comp (continuous_subtype_val.comp continuous_subtype_val)
  exact (Complex.continuous_ofReal.comp hc.norm).div hc (fun z ↦ z.2 j j.2)

/-- Continuous actual choice of the unique kernel normalization. -/
def ch29NormalizePhase (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (face i) = b i) (z : U₀) : zeroLevel v bounds :=
  ch29DiagonalOnLevel v bounds
    ((ch29KernelComplementHomeomorph v face b hb).symm
      (ch29ComplementInversePhase v bounds face z)).1 z.1

theorem ch29NormalizePhase_continuous (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (face i) = b i) :
    Continuous (ch29NormalizePhase v bounds face b hb) := by
  let a := fun z : U₀ ↦ ((ch29KernelComplementHomeomorph v face b hb).symm
    (ch29ComplementInversePhase v bounds face z)).1
  have ha : Continuous a := continuous_subtype_val.comp
    ((ch29KernelComplementHomeomorph v face b hb).symm.continuous.comp
      (ch29ComplementInversePhase_continuous v bounds face))
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  change Continuous (fun z : U₀ ↦ (a z j : ℂ) * z.1.1 j)
  exact (continuous_subtype_val.comp ((continuous_apply j).comp ha)).mul
    ((continuous_apply j).comp (continuous_subtype_val.comp continuous_subtype_val))

/-- Exact positive-real modulus formula on the complement. -/
theorem ch29NormalizePhase_apply_complement (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (face i) = b i) (z : U₀) (j : PhaseComplement face) :
    (ch29NormalizePhase v bounds face b hb z).1 j.1 = (‖z.1.1 j.1‖ : ℂ) := by
  let e := ch29KernelComplementHomeomorph v face b hb
  let t := ch29ComplementInversePhase v bounds face z
  have h : (e.symm t).1 j.1 = t j :=
    (ch29KernelComplementHomeomorph_apply v face b hb (e.symm t) j).symm.trans
      (congrFun (e.apply_symm_apply t) j)
  change ((e.symm t).1 j.1 : ℂ) * z.1.1 j.1 = _
  rw [h]
  exact div_mul_cancel₀ _ (z.2 j j.2)

/-- The normalized point lies on the positive-real slice. -/
theorem ch29NormalizePhase_positive (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (face i) = b i) (z : U₀) :
    ∀ j ∉ Set.range face, ∃ r : ℝ, 0 < r ∧
      (ch29NormalizePhase v bounds face b hb z).1 j = (r : ℂ) := by
  intro j hj
  exact ⟨_, norm_pos_iff.mpr (z.2 j hj),
    ch29NormalizePhase_apply_complement v bounds face b hb z ⟨j,hj⟩⟩

/-- The chosen normalization stays in the original kernel orbit. -/
theorem ch29NormalizePhase_sameOrbit (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (face i) = b i) (z : U₀) :
    (ch29KernelOrbitSetoid v bounds).r z.1 (ch29NormalizePhase v bounds face b hb z) := by
  let a := (ch29KernelComplementHomeomorph v face b hb).symm
      (ch29ComplementInversePhase v bounds face z)
  exact ⟨a.1, a.2, rfl⟩

/-- The continuous normalization is independent of a representative of
the original orbit in the nonvanishing patch. -/
theorem ch29NormalizePhase_eq_of_sameOrbit (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (face i) = b i) (z w : U₀)
    (he : (ch29KernelOrbitSetoid v bounds).r z.1 w.1) :
    ch29NormalizePhase v bounds face b hb z = ch29NormalizePhase v bounds face b hb w := by
  obtain ⟨y, _, hy⟩ := ch29Kernel_existsUnique_positiveRealRepresentative
    v bounds face b hb z.1 z.2
  have h₁ := hy _ ⟨ch29NormalizePhase_sameOrbit v bounds face b hb z,
    ch29NormalizePhase_positive v bounds face b hb z⟩
  have h₂ := hy _ ⟨(ch29KernelOrbitSetoid v bounds).trans he
      (ch29NormalizePhase_sameOrbit v bounds face b hb w),
    ch29NormalizePhase_positive v bounds face b hb w⟩
  exact h₁.trans h₂.symm

#print axioms ch29KernelComplementHomeomorph
#print axioms ch29NormalizePhase_continuous
#print axioms ch29NormalizePhase_apply_complement
#print axioms ch29NormalizePhase_eq_of_sameOrbit

end CannasHarness.Delzant
