import CannasHarness.Chapter28ActualNativeComparisonWholeCenter

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualNativeSignedAffineShear

variable {L D Y B S M E : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace L] [ChartedSpace D L]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "Iₗ" => 𝓘(ℝ,D)
local notation "X" => (L×(B×S))
local notation "X'" => (L×(Y×S))
local notation "V" => (D×(B×S))
local notation "V'" => (D×(Y×S))
local notation "Iₓ" => 𝓘(ℝ,V)
local notation "Iᵧ" => 𝓘(ℝ,V')
local notation "Iₘ" => 𝓘(ℝ,E)
local instance actualSignedSourceAtlas : ChartedSpace V X := prodChartedSpace D L (B×S) (B×S)
local instance actualAffineSourceAtlas : ChartedSpace V' X' := prodChartedSpace D L (Y×S) (Y×S)

/-- True native two-sided nonlinear free-momentum coordinate
change. The original angular and complex slice coordinates are
untouched. This is a smooth inverse even at the zero coordinate
or any collapsed phase face. -/
def actualNativeSignedAffineShear
    (Φ:Y≃L[ℝ]B) (q:S→B) (hq:ContDiff ℝ ∞ q) :
    Diffeomorph Iₓ Iᵧ X X' ∞ := by
  let F : X→X' := fun x↦(x.1,Φ.symm (x.2.1-q x.2.2),x.2.2)
  let R : X'→X := fun x↦(x.1,Φ x.2.1+q x.2.2,x.2.2)
  have hFS : ContDiff ℝ ∞ (fun x:B×S↦(Φ.symm (x.1-q x.2),x.2)) :=
    (Φ.symm.contDiff.comp (contDiff_fst.sub (hq.comp contDiff_snd))).prodMk contDiff_snd
  have hRS : ContDiff ℝ ∞ (fun x:Y×S↦(Φ x.1+q x.2,x.2)) :=
    ((Φ.contDiff.comp contDiff_fst).add (hq.comp contDiff_snd)).prodMk contDiff_snd
  have hF : ContMDiff Iₓ Iᵧ ∞ F := by
    rw [modelWithCornersSelf_prod,modelWithCornersSelf_prod]
    exact contMDiff_fst.prodMk (hFS.contMDiff.comp contMDiff_snd)
  have hR : ContMDiff Iᵧ Iₓ ∞ R := by
    rw [modelWithCornersSelf_prod,modelWithCornersSelf_prod]
    exact contMDiff_fst.prodMk (hRS.contMDiff.comp contMDiff_snd)
  exact ⟨⟨F,R,(by intro x; simp [F,R]),(by intro x; simp [F,R])⟩,hF,hR⟩

theorem actualNativeSignedAffineShear_apply
    (Φ:Y≃L[ℝ]B) (q:S→B) (hq:ContDiff ℝ ∞ q) (x:X) :
    actualNativeSignedAffineShear (D:=D) Φ q hq x=(x.1,Φ.symm (x.2.1-q x.2.2),x.2.2) := rfl

theorem actualNativeSignedAffineShear_symm_apply
    (Φ:Y≃L[ℝ]B) (q:S→B) (hq:ContDiff ℝ ∞ q) (x:X') :
    (actualNativeSignedAffineShear (D:=D) Φ q hq).symm x=(x.1,Φ x.2.1+q x.2.2,x.2.2) := rfl

/-- The signed native chart with the original affine chart's
exact target, preserving rather than replacing its local manifold
map. -/
def actualNativeSignedAffineChart
    (Φ:Y≃L[ℝ]B) (q:S→B) (hq:ContDiff ℝ ∞ q)
    (e:PartialDiffeomorph Iᵧ Iₘ X' M ∞) : PartialDiffeomorph Iₓ Iₘ X M ∞ :=
  (actualNativeSignedAffineShear (D:=D) Φ q hq).toPartialDiffeomorph.trans e

theorem actualNativeSignedAffineChart_source
    (Φ:Y≃L[ℝ]B) (q:S→B) (hq:ContDiff ℝ ∞ q)
    (e:PartialDiffeomorph Iᵧ Iₘ X' M ∞) (x:X) :
    x∈(actualNativeSignedAffineChart Φ q hq e).source ↔
      (x.1,Φ.symm (x.2.1-q x.2.2),x.2.2)∈e.source := by
  change x∈(Set.univ:Set X)∩((actualNativeSignedAffineShear (D:=D) Φ q hq)⁻¹' e.source) ↔ _
  rw [univ_inter]
  rfl

theorem actualNativeSignedAffineChart_target
    (Φ:Y≃L[ℝ]B) (q:S→B) (hq:ContDiff ℝ ∞ q)
    (e:PartialDiffeomorph Iᵧ Iₘ X' M ∞) :
    (actualNativeSignedAffineChart Φ q hq e).target=e.target := by
  change e.target∩((e.symm:M→X')⁻¹' (Set.univ:Set X'))=e.target
  simp

theorem actualNativeSignedAffineChart_apply
    (Φ:Y≃L[ℝ]B) (q:S→B) (hq:ContDiff ℝ ∞ q)
    (e:PartialDiffeomorph Iᵧ Iₘ X' M ∞) (x:X) :
    actualNativeSignedAffineChart Φ q hq e x=e (x.1,Φ.symm (x.2.1-q x.2.2),x.2.2) := rfl

theorem actualNativeSignedAffineChart_axis
    (Φ:Y≃L[ℝ]B) (q:S→B) (hq:ContDiff ℝ ∞ q) (h0:q 0=0)
    (e:PartialDiffeomorph Iᵧ Iₘ X' M ∞) (l:L) (hL:(l,0,0)∈e.source) :
    (l,0,0)∈(actualNativeSignedAffineChart Φ q hq e).source ∧
      actualNativeSignedAffineChart Φ q hq e (l,0,0)=e (l,0,0) := by
  refine ⟨(actualNativeSignedAffineChart_source Φ q hq e (l,0,0)).2 ?_,?_⟩
  · simpa only [h0,sub_zero,map_zero] using hL
  · rw [actualNativeSignedAffineChart_apply]
    simp only [h0,sub_zero,map_zero]

end CannasHarness.Chapter28ActualNativeSignedAffineShear
