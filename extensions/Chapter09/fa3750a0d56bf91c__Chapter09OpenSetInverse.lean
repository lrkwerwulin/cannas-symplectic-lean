import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.LocalDiffeomorph
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09OpenSetInverse
variable {Q E : Type*}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A genuinely constructed smooth partial diffeomorphism from one
invertible derivative on an open domain. No local inverse is supplied.
The smooth inverse is proved throughout the target, not only at its center. -/
theorem exists_partialDiffeomorph {s : Set Q} (hs : IsOpen s) (f : Q → E)
    (hf : ContDiffOn ℝ ∞ f s) (a : Q) (ha : a∈s) (L : Q ≃L[ℝ] E)
    (hD : HasFDerivAt f (L : Q →L[ℝ] E) a) :
    ∃ e : PartialDiffeomorph 𝓘(ℝ,Q) 𝓘(ℝ,E) Q E ∞,
      a∈e.source ∧ e.source⊆s ∧ (∀ x : Q, e x=f x) := by
  have hfa : ContDiffAt ℝ ∞ f a := hf.contDiffAt (hs.mem_nhds ha)
  let e := hfa.toOpenPartialHomeomorph f hD (by simp)
  have hae : a∈e.source := hfa.mem_toOpenPartialHomeomorph_source hD (by simp)
  let B := {x : Q | ∃ A : Q ≃L[ℝ] E, (A : Q →L[ℝ] E)=fderiv ℝ f x}
  have hB : B∈𝓝 a := by
    have hL := L.nhds
    rw [← hD.fderiv] at hL
    have hDf : ContinuousAt (fderiv ℝ f) a :=
      (hf.continuousOn_fderiv_of_isOpen hs (by simp)).continuousAt (hs.mem_nhds ha)
    exact hDf.preimage_mem_nhds hL
  obtain ⟨O,hOB,hO,haO⟩ := mem_nhds_iff.mp (inter_mem (hs.mem_nhds ha) hB)
  let r := e.restr O
  have hr (x : Q) : x∈r.source ↔ x∈e.source ∧ x∈O := by
    simp only [r,e.restr_source' O hO,mem_inter_iff]
  have hfr : (r : Q → E)=f := rfl
  have hdiff : ContDiffOn ℝ ∞ r r.source := by
    rw [hfr]
    exact hf.mono (fun x hx => (hOB ((hr x).mp hx).2).1)
  refine ⟨{
    toPartialEquiv := r.toPartialEquiv
    open_source := r.open_source
    open_target := r.open_target
    contMDiffOn_toFun := hdiff.contMDiffOn
    contMDiffOn_invFun := ?_ },(hr a).mpr ⟨hae,haO⟩,
      fun x hx => (hOB ((hr x).mp hx).2).1,fun _ => rfl⟩
  apply ContDiffOn.contMDiffOn
  intro y hy
  have hx : r.symm y∈r.source := r.map_target hy
  obtain ⟨A,hA⟩ := (hOB ((hr _).mp hx).2).2
  have hd : HasFDerivAt r (A : Q →L[ℝ] E) (r.symm y) := by
    rw [hfr,hA]
    exact ((hf _ (hOB ((hr _).mp hx).2).1).contDiffAt
      (hs.mem_nhds (hOB ((hr _).mp hx).2).1)).differentiableAt (by simp) |>.hasFDerivAt
  exact (r.contDiffAt_symm hy hd (hdiff.contDiffAt (r.open_source.mem_nhds hx))).contDiffWithinAt

#print axioms exists_partialDiffeomorph
end CannasHarness.Smooth.Ch09OpenSetInverse
