import CannasHarness.Chapter30ActualPhaseImageLevelOrbitQuotient
import CannasHarness.Chapter30ActualOriginalPhaseMomentFactor

/-! On the original local phase image, the actual original action
restricts to the image and its literal moment level. Thus the
orbit quotient being compared is the original one; the finite
slice action is not replaced by another group or a free model. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualLiteralImageLevelOrbitQuotient
open Ch30ActualSliceLevelAtlas Ch30ActualFreePhaseReduction Ch30FiniteCoverVolume

section Data
variable {G D E X M V : Type*} [Group G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]

@[reducible]
def actualOriginalPhaseImageAction
    (ψ : SmoothAction D G E M) (O : Opens M)
    (hO : ∀ (a : G) (x : O),ψ.action a x.val∈O) : MulAction G O where
  smul a x := ⟨ψ.action a x.val,hO a x⟩
  one_smul x := Subtype.ext (ψ.one x.val)
  mul_smul a b x := Subtype.ext (ψ.mul a b x.val)

variable [TopologicalSpace X]

def ActualOriginalFiniteImageLevelOrbitQuotientData
    (ψ : SmoothAction D G E M) (μ : M→V)
    (O : Opens M) (s : X→M) (H : Subgroup G) [MulAction H X]
    (q : G×X→O) (c : V) : Prop :=
  ∃ (hO : ∀ (a : G) (x : O),ψ.action a x.val∈O)
    (hF : (μ∘(Subtype.val : O→M))∘q=(μ∘s)∘(Prod.snd : G×X→X)),
    letI := actualOriginalPhaseImageAction ψ O hO
    ActualFinitePhaseMomentOrbitQuotientComparison H q (μ∘(Subtype.val : O→M)) (μ∘s) hF c
end Data

section Geometry
variable {G D E X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace X]
local notation "TD" => (D→L[ℝ]ℝ)

theorem actual_original_finite_image_level_orbit_quotient
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (μ : M→TD) (hμ : IsMomentMap ψ w μ)
    (O : Opens M) (s : X→M) (H : Subgroup G) [MulAction H X] (q : G×X→O)
    (hPhase : (Subtype.val : O→M)∘q=fun t : G×X=>ψ.action t.1 (s t.2))
    (hCov : letI := actualDiagonalSliceAction (S:=X) H; IsQuotientCoveringMap q H) (c : TD) :
    ActualOriginalFiniteImageLevelOrbitQuotientData ψ μ O s H q c := by
  letI := actualDiagonalSliceAction (S:=X) H
  let F := (Subtype.val : O→M)∘q
  let ν := μ∘(Subtype.val : O→M)
  let m := μ∘s
  have he (a : G) (x : G×X) : F (a*x.1,x.2)=ψ.action a (F x) :=
    (congrFun hPhase (a*x.1,x.2)).trans
      ((ψ.mul a x.1 (s x.2)).trans (congrArg (ψ.action a) (congrFun hPhase x).symm))
  have hO (a : G) (z : O) : ψ.action a z.val∈O := by
    obtain ⟨x,rfl⟩ := hCov.surjective z
    exact he a x ▸ (q (a*x.1,x.2)).property
  letI := actualOriginalPhaseImageAction ψ O hO
  have hν (g : G) (z : O) : ν (g•z)=ν z :=
    actual_original_phase_moment_action_invariant ψ w μ hμ g z.val
  have hEq (g : G) (x : G×X) : q (g*x.1,x.2)=g•q x := Subtype.ext (he g x)
  have hF : ν∘q=m∘(Prod.snd : G×X→X) :=
    actual_original_phase_moment_factors ψ w μ hμ s F hPhase
  exact ⟨hO,hF,actual_finite_phase_moment_orbit_quotient_comparison H q ν m hF hEq hν hCov c⟩
end Geometry

#print axioms actualOriginalPhaseImageAction
#print axioms actual_original_finite_image_level_orbit_quotient
end CannasHarness.Smooth.Ch30ActualLiteralImageLevelOrbitQuotient
