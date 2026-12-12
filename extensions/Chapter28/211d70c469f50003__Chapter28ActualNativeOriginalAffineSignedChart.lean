import CannasHarness.Chapter28ActualNativeSignedAffineShear
import CannasHarness.Chapter28ActualMomentRestrictionAlongTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualMomentRestrictionAlongTorus
open CannasHarness.Chapter28ActualNativeSignedAffineShear

section Moment
variable {G A E M : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace A G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The actual original moment is invariant by the unchanged
abelian action, as a consequence of the native equivariant moment
equation and true adjoint derivative. -/
theorem actualOriginalMoment_invariant_of_abelian
    (ψ:SmoothAction A G E M) (η:SymplecticForm E M)
    (μ:M→A→L[ℝ]ℝ) (hμ:IsMomentMap ψ η μ) (g:G) (x:M) : μ (ψ.action g x)=μ x := by
  apply ContinuousLinearMap.ext
  intro a
  exact (hμ.equivariant g x a).trans (congrArg (μ x) (actualAbelianAdjointAtOne_apply g⁻¹ a))
end Moment

variable {L D G A Y S M E J I K : Type} [Fintype J]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group L] [TopologicalSpace L] [ChartedSpace D L]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace A G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "B" => (J→ℝ)
local notation "X" => (L×(B×S))
local notation "X'" => (L×(Y×S))
local notation "V" => (D×(B×S))
local notation "V'" => (D×(Y×S))
local notation "Iₓ" => 𝓘(ℝ,V)
local notation "Iᵧ" => 𝓘(ℝ,V')
local notation "Iₘ" => 𝓘(ℝ,E)
local instance actualSignedSourceAtlas : ChartedSpace V X := prodChartedSpace D L (B×S) (B×S)
local instance actualAffineSourceAtlas : ChartedSpace V' X' := prodChartedSpace D L (Y×S) (Y×S)

def actualNativeMomentFreeTail (Q:S→A→L[ℝ]ℝ) (f:J→A) (w:S) (j:J) : ℝ := Q w (f j)

theorem actualNativeMomentFreeTail_smooth
    (Q:S→A→L[ℝ]ℝ) (hQ:ContDiff ℝ ∞ Q) (f:J→A) :
    ContDiff ℝ ∞ (actualNativeMomentFreeTail Q f) := by
  apply contDiff_pi.mpr
  intro j
  exact (ContinuousLinearMap.apply ℝ ℝ (f j)).contDiff.comp hQ

/-- Convert a genuine native original affine moment chart to
a true native signed chart, even when quadratic slice terms occur
in the original free columns. The full native chart target and
its actual orbit unchanged. Marked stability and equivariance
follow from the original affine chart, with the needed phase
invariance of the correction *deduced* from the original
abelian moment, not assumed globally. -/
theorem exists_actualNativeOriginalSignedChart_of_affine
    (ψ:SmoothAction A G E M) (η:SymplecticForm E M) (μ:M→A→L[ℝ]ℝ)
    (hμ:IsMomentMap ψ η μ)
    (e:PartialDiffeomorph Iᵧ Iₘ X' M ∞)
    (r:L→*G) (H:Subgroup G) (ρ:H→*(S≃L[ℝ]S)) (Φ:Y≃L[ℝ]B) (Ψ:S≃L[ℝ](K→ℂ))
    (κ:I→K) (lin:Y→L[ℝ](A→L[ℝ]ℝ)) (Q:S→A→L[ℝ]ℝ) (hQ:ContDiff ℝ ∞ Q) (hQ0:Q 0=0)
    (c:A→L[ℝ]ℝ) (f:J→A) (active:I→A) (γ:ℝ)
    (hAxis:∀l:L,(l,0,0)∈e.source)
    (hSrc:∀l:L,∀h:H,∀x:X',x∈e.source→(l*x.1,x.2.1,ρ h x.2.2)∈e.source)
    (hAct:∀l:L,∀h:H,∀x∈e.source,e (l*x.1,x.2.1,ρ h x.2.2)=ψ.action (r l*h.val) (e x))
    (hForm:∀x∈e.source,μ (e x)=c+lin x.2.1+Q x.2.2)
    (hF:∀y:Y,∀j:J,lin y (f j)=Φ y j)
    (hL:∀y:Y,∀i:I,lin y (active i)=0)
    (hA:∀w:S,∀i:I,Q w (active i)= -(γ*Complex.normSq (Ψ w (κ i)))) :
    ∃ E':PartialDiffeomorph Iₓ Iₘ X M ∞,
      E'.target=e.target ∧
      (∀l:L,(l,0,0)∈E'.source ∧ E' (l,0,0)=e (l,0,0)) ∧
      (∀l:L,∀h:H,∀x:X,x∈E'.source→
        (l*x.1,x.2.1,ρ h x.2.2)∈E'.source ∧ E' (l*x.1,x.2.1,ρ h x.2.2)=
          ψ.action (r l*h.val) (E' x)) ∧
      (∀x∈E'.source,∀j:J,μ (E' x) (f j)=c (f j)+x.2.1 j) ∧
      ∀x∈E'.source,∀i:I,μ (E' x) (active i)=c (active i)-γ*Complex.normSq (Ψ x.2.2 (κ i)) := by
  let q : S→B := actualNativeMomentFreeTail Q f
  let hq : ContDiff ℝ ∞ q := actualNativeMomentFreeTail_smooth Q hQ f
  let E' := actualNativeSignedAffineChart Φ q hq e
  let sh : X→X' := fun x↦(x.1,Φ.symm (x.2.1-q x.2.2),x.2.2)
  have h0 : q 0=0 := by
    funext j
    change Q 0 (f j)=0
    rw [hQ0,zero_apply]
  have hm (x:X) : x∈E'.source↔sh x∈e.source := actualNativeSignedAffineChart_source Φ q hq e x
  have hv (x:X) : E' x=e (sh x) := actualNativeSignedAffineChart_apply Φ q hq e x
  refine ⟨E',actualNativeSignedAffineChart_target Φ q hq e,
    (fun l↦actualNativeSignedAffineChart_axis Φ q hq h0 e l (hAxis l)),?_,?_,?_⟩
  · intro l h x hx
    let y : X' := sh x
    let z : X' := (l*y.1,y.2.1,ρ h y.2.2)
    let xh : X := (l*x.1,x.2.1,ρ h x.2.2)
    have hy : y∈e.source := (hm x).1 hx
    have hz : z∈e.source := hSrc l h y hy
    have ha : e z=ψ.action (r l*h.val) (e y) := hAct l h y hy
    have hμe : μ (e z)=μ (e y) := (congrArg μ ha).trans
      (actualOriginalMoment_invariant_of_abelian ψ η μ hμ (r l*h.val) (e y))
    have hQe : Q (ρ h x.2.2)=Q x.2.2 :=
      add_left_cancel ((hForm z hz).symm.trans (hμe.trans (hForm y hy)))
    have hqE : q (ρ h x.2.2)=q x.2.2 :=
      congrArg (fun a:A→L[ℝ]ℝ↦fun j:J↦a (f j)) hQe
    have he : sh xh=z := by
      change (l*x.1,Φ.symm (x.2.1-q (ρ h x.2.2)),ρ h x.2.2)=
        (l*x.1,Φ.symm (x.2.1-q x.2.2),ρ h x.2.2)
      rw [hqE]
    refine ⟨(hm xh).2 (he.symm ▸ hz),?_⟩
    exact (hv xh).trans ((congrArg (e:X'→M) he).trans
      (ha.trans (congrArg (ψ.action (r l*h.val)) (hv x).symm)))
  · intro x hx j
    have h := congrArg (fun d:A→L[ℝ]ℝ↦d (f j)) (hForm (sh x) ((hm x).1 hx))
    change μ (e (sh x)) (f j)=c (f j)+lin (Φ.symm (x.2.1-q x.2.2)) (f j)+Q x.2.2 (f j) at h
    rw [hF,Φ.apply_symm_apply] at h
    change μ (e (sh x)) (f j)=c (f j)+(x.2.1 j-Q x.2.2 (f j))+Q x.2.2 (f j) at h
    rw [hv]
    linarith only [h]
  · intro x hx i
    have h := congrArg (fun d:A→L[ℝ]ℝ↦d (active i)) (hForm (sh x) ((hm x).1 hx))
    change μ (e (sh x)) (active i)=c (active i)+lin (sh x).2.1 (active i)+Q x.2.2 (active i) at h
    rw [hL,add_zero,hA,←sub_eq_add_neg] at h
    rw [hv]
    exact h

end CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
