import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# The actual smooth fixed branch at zero signed end time

A signed Picard operator has zero path derivative when its end time
is zero, even at a nonstationary starting point. This independently
proves the precise Banach branch step needed there. No previously
chosen branch, its continuity, or its smoothness is supplied.
The still separate compact-path superposition and integration
operators are not postulated or claimed in this module.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace CannasHarness.Smooth.Ch18SignedPicardFixedBranch

section LocalInverse

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]

/-- A global smooth map with one invertible derivative has an actual
local inverse smooth throughout a genuine open target neighborhood.
Smoothness is proved pointwise on the neighborhood, not merely at
its center, and the inverse is the native Banach IFT inverse. -/
theorem exists_smooth_localInverse (G : Q → Q) (hG : ContDiff ℝ ∞ G)
    (q : Q) (L : Q ≃L[ℝ] Q) (hD : HasFDerivAt G (L : Q →L[ℝ] Q) q) :
    ∃ V : Set Q, IsOpen V ∧ G q ∈ V ∧ ∃ g : Q → Q,
      g (G q) = q ∧ ContDiffOn ℝ ∞ g V ∧ ∀ y ∈ V, G (g y) = y := by
  let e := hG.contDiffAt.toOpenPartialHomeomorph G hD (by simp)
  have hq : q ∈ e.source := hG.contDiffAt.mem_toOpenPartialHomeomorph_source hD (by simp)
  have hGq : G q ∈ e.target := e.map_source hq
  let B := {x : Q | ∃ A : Q ≃L[ℝ] Q, (A : Q →L[ℝ] Q) = fderiv ℝ G x}
  have hB : B ∈ 𝓝 q := by
    have hh := L.nhds
    rw [← hD.fderiv] at hh
    exact ((hG.of_le (by simp) : ContDiff ℝ 1 G).continuous_fderiv one_ne_zero).continuousAt.preimage_mem_nhds hh
  obtain ⟨O, hOB, hO, hqO⟩ := mem_nhds_iff.mp hB
  let V := e.target ∩ e.symm ⁻¹' O
  have hV : IsOpen V := e.isOpen_inter_preimage_symm hO
  have hqV : G q ∈ V := ⟨hGq, by change e.symm (e q) ∈ O; rw [e.left_inv hq]; exact hqO⟩
  refine ⟨V, hV, hqV, e.symm, e.left_inv hq, ?_, fun y hy => e.right_inv hy.1⟩
  intro y hy
  obtain ⟨A, hA⟩ := hOB hy.2
  have hDA : HasFDerivAt G (A : Q →L[ℝ] Q) (e.symm y) := by
    rw [hA]
    exact (hG.differentiable (by simp) _).hasFDerivAt
  exact (e.contDiffAt_symm hy.1 hDA hG.contDiffAt).contDiffWithinAt

end LocalInverse

section FixedBranch

variable {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- The literal triangular derivative when the path derivative vanishes. -/
def residualEquiv (A : P →L[ℝ] X) : (P × X) ≃L[ℝ] (P × X) where
  toFun q := (q.1, q.2 - A q.1)
  invFun q := (q.1, q.2 + A q.1)
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp
  map_add' q r := by
    apply Prod.ext
    · rfl
    · change (q.2 + r.2) - A (q.1 + r.1) =
        (q.2 - A q.1) + (r.2 - A r.1)
      rw [map_add]
      abel
  map_smul' c q := by ext <;> simp [smul_sub]
  continuous_toFun := continuous_fst.prodMk (continuous_snd.sub (A.continuous.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.add (A.continuous.comp continuous_fst))

/-- This is the actual signed-end-time Picard branch prerequisite.
Zero path derivative is required only at the original fixed point;
all nearby regularity and actual fixed points are derived by the IFT. -/
theorem exists_smooth_fixedBranch_of_pathDerivative_zero
    (T : P × X → X) (hT : ContDiff ℝ ∞ T) (p : P) (x : X)
    (h0 : T (p, x) = x)
    (hzero : (fderiv ℝ T (p, x)).comp (ContinuousLinearMap.inr ℝ P X) = 0) :
    ∃ U : Set P, IsOpen U ∧ p ∈ U ∧ ∃ w : P → X,
      w p = x ∧ ContDiffOn ℝ ∞ w U ∧ ∀ q ∈ U, T (q, w q) = w q := by
  let A := fderiv ℝ T (p, x)
  let AP : P →L[ℝ] X := A.comp (ContinuousLinearMap.inl ℝ P X)
  have hA (q : P × X) : A q = AP q.1 := by
    have hz : A (0, q.2) = 0 :=
      congrArg (fun B : X →L[ℝ] X => B q.2) hzero
    calc
      A q = A ((q.1, 0) + (0, q.2)) := by congr 1; simp
      _ = A (q.1, 0) + A (0, q.2) := map_add _ _ _
      _ = AP q.1 := by rw [hz, add_zero]; rfl
  let G : P × X → P × X := fun q => (q.1, q.2 - T q)
  have hG : ContDiff ℝ ∞ G := contDiff_fst.prodMk (contDiff_snd.sub hT)
  have hD : HasFDerivAt G (residualEquiv AP : (P × X) →L[ℝ] (P × X)) (p, x) := by
    have hd := (hasFDerivAt_fst (p := (p, x))).prodMk
      ((hasFDerivAt_snd (p := (p, x))).sub ((hT.differentiable (by simp) _).hasFDerivAt))
    have he : (ContinuousLinearMap.fst ℝ P X).prod
        (ContinuousLinearMap.snd ℝ P X - A) =
        (residualEquiv AP : (P × X) →L[ℝ] (P × X)) := by
      ext q <;> simp [residualEquiv, hA]
    exact he ▸ hd
  obtain ⟨V, hV, hpV, g, hg0, hg, hgEq⟩ :=
    exists_smooth_localInverse G hG (p, x) (residualEquiv AP) hD
  have hG0 : G (p, x) = (p, 0) := by simp only [G, h0, sub_self]
  let j : P → P × X := fun q => (q, 0)
  let U := j ⁻¹' V
  have hj : ContDiff ℝ ∞ j := contDiff_id.prodMk contDiff_const
  have hU : IsOpen U := hV.preimage hj.continuous
  have hpU : p ∈ U := by change (p, (0 : X)) ∈ V; rwa [hG0] at hpV
  let w : P → X := fun q => (g (j q)).2
  have hw0 : w p = x := by
    change (g (p, 0)).2 = x
    rw [← hG0, hg0]
  have hw : ContDiffOn ℝ ∞ w U :=
    (hg.comp hj.contDiffOn (fun _ hq => hq)).snd
  refine ⟨U, hU, hpU, w, hw0, hw, ?_⟩
  intro q hq
  have he := hgEq (j q) hq
  change ((g (j q)).1, (g (j q)).2 - T (g (j q))) = (q, 0) at he
  have hfirst : (g (j q)).1 = q := congrArg Prod.fst he
  have hpoint : g (j q) = (q, w q) := Prod.ext hfirst rfl
  have hsecond : (g (j q)).2 - T (g (j q)) = 0 := congrArg Prod.snd he
  exact (congrArg T hpoint).symm.trans (sub_eq_zero.mp hsecond).symm

end FixedBranch
end CannasHarness.Smooth.Ch18SignedPicardFixedBranch
