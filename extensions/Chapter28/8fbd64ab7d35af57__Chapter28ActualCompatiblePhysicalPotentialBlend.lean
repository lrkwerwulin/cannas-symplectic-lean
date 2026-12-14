import CannasHarness.Chapter28ActualCompactPhysicalBumpCover
import Mathlib.Analysis.Calculus.FDeriv.Mul

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter
open scoped ContDiff Topology
namespace CannasHarness.Chapter28ActualCompatiblePhysicalPotentialBlend
open CannasHarness.Chapter28ActualCompactPhysicalBumpCover

variable {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def actualPhysicalBlendedScalar (χ L R:V→ℝ) : V→ℝ :=
  fun v↦χ v*L v+(1-χ v)*R v

set_option backward.isDefEq.respectTransparency true in
/-- The two actual Leibniz multiplier terms cancel, not separately
but because scalar values agree at the shared physical point.
The remaining weighted derivative is the SAME within derivative. -/
theorem actualPhysicalBlendedScalar_leibniz_cancel (S:Set V) (v:V)
    (χ L R:V→ℝ) (D d:V→L[ℝ]ℝ)
    (hχ:HasFDerivWithinAt χ D S v)
    (hL:HasFDerivWithinAt L d S v) (hR:HasFDerivWithinAt R d S v) (hEq:L v=R v) :
    HasFDerivWithinAt (actualPhysicalBlendedScalar χ L R) d S v := by
  have h := (hχ.mul hL).add ((hχ.const_sub 1).mul hR)
  have he : (χ v•d+L v•D)+((1-χ v)•d+R v•(-D))=d := by
    ext z
    simp only [_root_.add_apply,_root_.smul_apply,
      _root_.neg_apply,smul_eq_mul]
    rw [hEq]
    ring
  rw [he] at h
  exact h

/-- A real two-branch partition, only on the chosen ordinary open
neighborhood of the compact physical region. The scalar and
its derivative are literally those of the appropriate branch. -/
structure ActualCompatiblePhysicalBlend (P U₀ U₁ K:Set V) (L R:V→ℝ) where
  weight : V→ℝ
  window : Set V
  scalar : V→ℝ
  weight_smooth : ContDiff ℝ ∞ weight
  weight_unit : ∀v:V,weight v∈Icc (0:ℝ) 1
  weight_support : tsupport weight⊆U₀
  open_window : IsOpen window
  covers : K⊆window
  within_union : window⊆U₀∪U₁
  formula : scalar=actualPhysicalBlendedScalar weight L R
  smooth : ContDiffOn ℝ ∞ scalar (P∩window)
  same_left : EqOn scalar L (P∩(window∩U₀))
  same_right : EqOn scalar R (P∩(window∩U₁))
  derivative_left : EqOn (fderivWithin ℝ scalar (P∩window)) (fderivWithin ℝ L (P∩U₀))
    (P∩(window∩U₀))
  derivative_right : EqOn (fderivWithin ℝ scalar (P∩window)) (fderivWithin ℝ R (P∩U₁))
    (P∩(window∩U₁))

omit [NormedSpace ℝ V] in
private theorem inter_open_mem_physical_nhds {P W U:Set V} {v:V} (ho:IsOpen U) (hv:v∈U) :
    P∩(W∩U)∈𝓝[P∩W] v := by
  rw [←inter_assoc]
  exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hv))

/-- Construct the two-branch partition using compactness. The
weights need not have disjoint supports: their values sum to one
in the displayed scalar, and compatibility is used at every
physical point where both branches are used. -/
theorem exists_actualCompatiblePhysicalBlend [FiniteDimensional ℝ V]
    (P U₀ U₁ K:Set V) (hP:Convex ℝ P) (hi:(interior P).Nonempty)
    (ho₀:IsOpen U₀) (ho₁:IsOpen U₁) (hK:IsCompact K) (hKW:K⊆U₀∪U₁)
    (L R:V→ℝ) (hL:ContDiffOn ℝ ∞ L (P∩U₀)) (hR:ContDiffOn ℝ ∞ R (P∩U₁))
    (hEq:EqOn R L (P∩(U₀∩U₁))) :
    Nonempty (ActualCompatiblePhysicalBlend P U₀ U₁ K L R) := by
  have hKleft : K\U₁⊆U₀ := fun _ hv↦(hKW hv.1).resolve_right hv.2
  obtain ⟨χ,O,hχ,hO,hKO,hOU,_,hS,hOne,hUnit⟩ :=
    exists_actualCompactPhysicalBumpCover (K\U₁) U₀ (hK.diff ho₁) ho₀ hKleft
  let W := U₁∪O
  let g := actualPhysicalBlendedScalar χ L R
  have hW : IsOpen W := ho₁.union hO
  have hK' : K⊆W := by
    intro v hv
    by_cases h:v∈U₁
    · exact Or.inl h
    · exact Or.inr (hKO ⟨hv,h⟩)
  have hSub : W⊆U₀∪U₁ :=
    fun _ hv↦hv.elim (fun h↦Or.inr h) (fun h↦Or.inl (hOU h))
  have hEqL : EqOn g L (P∩(W∩U₀)) := by
    intro v hv
    change χ v*L v+(1-χ v)*R v=L v
    by_cases h:v∈U₁
    · have he : R v=L v := hEq ⟨hv.1,hv.2.2,h⟩
      rw [he]
      ring
    · have hvO : v∈O := hv.2.1.resolve_left h
      have h1 : χ v=1 := hOne hvO
      rw [h1]
      ring
  have hEqR : EqOn g R (P∩(W∩U₁)) := by
    intro v hv
    change χ v*L v+(1-χ v)*R v=R v
    by_cases h:v∈U₀
    · have he : L v=R v := (hEq ⟨hv.1,h,hv.2.2⟩).symm
      rw [he]
      ring
    · have h0 : χ v=0 := image_eq_zero_of_notMem_tsupport (fun hs↦h (hS hs))
      rw [h0]
      ring
  have hCD {U:Set V} {F:V→ℝ} (ho:IsOpen U) (hF:ContDiffOn ℝ ∞ F (P∩U))
      (hE:EqOn g F (P∩(W∩U))) (v:V) (hv:v∈P∩(W∩U)) :
      ContDiffWithinAt ℝ ∞ g (P∩W) v := by
    have hV := (hF v ⟨hv.1,hv.2.2⟩).mono (show P∩(W∩U)⊆P∩U from fun _ h↦⟨h.1,h.2.2⟩)
    exact (hV.congr_of_mem hE hv).mono_of_mem_nhdsWithin (inter_open_mem_physical_nhds ho hv.2.2)
  have hg : ContDiffOn ℝ ∞ g (P∩W) := by
    intro v hv
    rcases hSub hv.2 with h|h
    · exact hCD ho₀ hL hEqL v ⟨hv.1,hv.2,h⟩
    · exact hCD ho₁ hR hEqR v ⟨hv.1,hv.2,h⟩
  have hd {U:Set V} {F:V→ℝ} (ho:IsOpen U) (hF:ContDiffOn ℝ ∞ F (P∩U))
      (hE:EqOn g F (P∩(W∩U))) (v:V) (hv:v∈P∩(W∩U)) :
      fderivWithin ℝ g (P∩W) v=fderivWithin ℝ F (P∩U) v := by
    have hV := (hF.differentiableOn (by simp) v ⟨hv.1,hv.2.2⟩).hasFDerivWithinAt.mono
      (show P∩(W∩U)⊆P∩U from fun _ h↦⟨h.1,h.2.2⟩)
    have hDV := (hV.congr' hE hv).mono_of_mem_nhdsWithin (inter_open_mem_physical_nhds ho hv.2.2)
    exact hDV.fderivWithin ((uniqueDiffOn_convex hP hi).inter hW v ⟨hv.1,hv.2.1⟩)
  exact ⟨⟨χ,W,g,hχ,hUnit,hS,hW,hK',hSub,rfl,hg,hEqL,hEqR,hd ho₀ hL hEqL,hd ho₁ hR hEqR⟩⟩

#print axioms actualPhysicalBlendedScalar_leibniz_cancel
#print axioms exists_actualCompatiblePhysicalBlend
end CannasHarness.Chapter28ActualCompatiblePhysicalPotentialBlend
