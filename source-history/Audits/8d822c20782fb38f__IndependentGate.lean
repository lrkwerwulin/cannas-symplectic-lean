import CannasHarness.Chapter30ActualToricConnectedRegularFiberDH

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
noncomputable section
open Set Function Topology Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal

namespace CannasHarness.Smooth.Ch30ToricConnectedFiber.Raw
open Ch30ToricAngular Ch30ToricConditional Ch30CriticalTarget
open Ch30ActualLiteralImageLevelOrbitQuotient Ch30ActualCrossWindow
open CannasHarness.Chapter29StandardCircleProductManifold
local notation "DD" => CircleProductModel (Fin 2)
local notation "GG" => (Fin 2→Circle)
local notation "TD" => (DD→L[ℝ]ℝ)
local notation "E4" => RealCoordinates 4
local notation "VR" => (Fin 2→ℝ)
local instance rawConnectedToricAtlas : ChartedSpace DD GG := standardCircleProductChartedSpace (Fin 2)

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (RealCoordinates 4) M]
  [IsManifold 𝓘(ℝ,RealCoordinates 4) ∞ M]

/-- Actual proper map with a literal connected regular fiber:
both finiteness of the true orbit quotient and the equality
with the range of the original group action are deduced. -/
theorem raw_proper_regular_rank_two_connected_level_is_actual_orbit
    (ψ : SmoothAction DD GG E4 M) (w : SymplecticForm E4 M)
    (f : M→TD) (hm : IsMomentMap ψ w f) (hs : ψ.IsSymplectic w) (hP : IsProperMap f)
    (c : TD) (p : M) (hp : f p=c)
    (hr : ∀ q : M,f q=c→Surjective (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,TD) f q : E4→L[ℝ]TD))
    (hC : IsConnected {x : M | f x=c}) :
    Finite (ActualOriginalLiteralMomentOrbitSpace (n:=2) f hm c) ∧
      {x : M | f x=c}=range (fun g : GG=>ψ.action g p) := by
  refine ⟨actual_toric_compact_regular_original_level_finite_orbit_quotient (n:=2)
      f hm c hs rfl (fun z=>hr z.val z.property) (hP.isCompact_preimage isCompact_singleton),?_⟩
  exact (actual_toric_regular_original_level_preconnected_iff_orbit_range (n:=2) f hm c hs rfl
    (fun z=>hr z.val z.property) ⟨p,hp⟩).mp hC.isPreconnected

def rawAngle (f : M→TD) (p : M) (i : Fin 2) : ℝ :=
  f p ((mfderiv 𝓘(ℝ,VR) 𝓘(ℝ,DD) (fun (a : VR) (j : Fin 2)=>Circle.exp (a j)) 0 :
    VR→L[ℝ]DD) (Pi.single i 1))

omit [TopologicalSpace M] [T2Space M] [ChartedSpace E4 M] [IsManifold 𝓘(ℝ,E4) ∞ M] in
private theorem raw_angle_eq (f : M→TD) : rawAngle f=actualToricOriginalAngularMoment f := by
  have he : (fun (a : VR) (j : Fin 2)=>Circle.exp (a j))=actualToricAngularExp (I:=Fin 2) := by
    funext a j
    exact (actual_toric_angular_exp_apply a j).symm
  funext p i
  change f p ((mfderiv 𝓘(ℝ,VR) 𝓘(ℝ,DD) (fun (a : VR) (j : Fin 2)=>Circle.exp (a j)) 0 :
    VR→L[ℝ]DD) (Pi.single i 1))=actualToricAngularDualCoordinates (f p) i
  rw [he]
  exact (actual_toric_angular_dual_coordinates_apply (f p) i).symm

variable [Nonempty M] [PreconnectedSpace M] [SecondCountableTopology M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (CircleProductModel (Fin 2)→L[ℝ]ℝ)]
  [BorelSpace (CircleProductModel (Fin 2)→L[ℝ]ℝ)]

/-- Actual angle `d(Circle.exp)_0`, arbitrary Borel tests and
real total volume. The only geometric premise beyond original
compact effective toric data is the explicit regular-fiber
connectedness criterion. Neither freeness nor orbit equality
is supplied in this independent test. -/
theorem raw_effective_rank_two_angular_borel_of_preconnected_regular_fibers
    (ψ : SmoothAction DD GG E4 M) (w : SymplecticForm E4 M) (η : LiouvilleMeasure (n:=2) w)
    (f : M→TD) (hm : IsMomentMap ψ w f) (hs : ψ.IsSymplectic w)
    (hEff : ∀ g : GG,(∀ p : M,ψ.action g p=p)→g=1)
    (hConn : ∀ c : TD,
      (∀ p : M,f p=c→Surjective (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,TD) f p : E4→L[ℝ]TD))→
        IsPreconnected {p : M | f p=c}) (A : Set VR) (hA : MeasurableSet A) :
    η.measure ((rawAngle f) ⁻¹' A) =
      ENNReal.ofReal ((2*Real.pi)^2) * volume (A∩range (rawAngle f)) ∧
    η.measure univ<(⊤:ℝ≥0∞) ∧
    (η.measure univ).toReal=(2*Real.pi)^2*(volume (range (rawAngle f))).toReal := by
  have hC : ∀ c∈(actualMomentCriticalValueSet (E:=E4) f)ᶜ,
      IsPreconnected (f ⁻¹' ({c}:Set TD)) := by
    intro c hc
    apply hConn
    intro p hp
    exact actual_toric_original_regular_value_band_regular_preimage (n:=2) f
      (show f p∈(actualMomentCriticalValueSet (E:=E4) f)ᶜ from hp.symm ▸ hc)
  rw [raw_angle_eq f]
  constructor
  · have hM : Measurable (actualToricOriginalAngularMoment f) :=
      (actualToricAngularDualCoordinates (I:=Fin 2)).continuous.measurable.comp hm.smooth.continuous.measurable
    rw [←Measure.map_apply hM hA]
    change duistermaatHeckmanMeasure η (actualToricOriginalAngularMoment f) A=_
    rw [actual_toric_proper_effective_preconnected_regular_fibers_angular_DH (n:=2)
      f hm hs η rfl hm.smooth.continuous.isProperMap hEff hC,
      Measure.smul_apply,Measure.restrict_apply hA,smul_eq_mul]
    rfl
  · exact actual_toric_compact_effective_preconnected_regular_fibers_angular_volume (n:=2)
      f hm hs η rfl hEff hC

#print axioms raw_proper_regular_rank_two_connected_level_is_actual_orbit
#print axioms raw_effective_rank_two_angular_borel_of_preconnected_regular_fibers
end CannasHarness.Smooth.Ch30ToricConnectedFiber.Raw
