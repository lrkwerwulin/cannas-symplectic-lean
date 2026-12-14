import CannasHarness.Chapter30ActualToricAngularBorelDH

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set Function Topology Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ToricConditional.Raw
open Ch30ToricAngular Ch30CriticalTarget Ch30ActualAffineSupport
open CannasHarness.Chapter29StandardCircleProductManifold
local notation "DD" => CircleProductModel (Fin 2)
local notation "GG" => (Fin 2→Circle)
local notation "TD" => (DD→L[ℝ]ℝ)
local notation "E4" => RealCoordinates 4
local notation "V2" => (Fin 2→ℝ)
local instance rawRankTwoBorelAtlas : ChartedSpace DD GG := standardCircleProductChartedSpace (Fin 2)

variable {M : Type}

def rawRankTwoAngle (f : M→TD) (p : M) (i : Fin 2) : ℝ :=
  f p ((mfderiv 𝓘(ℝ,V2) 𝓘(ℝ,DD) (fun (a : V2) (j : Fin 2)=>Circle.exp (a j)) 0 :
      V2→L[ℝ]DD) (Pi.single i 1))

private theorem raw_rank_two_angle_eq (f : M→TD) :
    rawRankTwoAngle f=actualToricOriginalAngularMoment f := by
  have he : (fun (a : V2) (j : Fin 2)=>Circle.exp (a j))=actualToricAngularExp (I:=Fin 2) := by
    funext a j
    exact (actual_toric_angular_exp_apply a j).symm
  funext p i
  change f p ((mfderiv 𝓘(ℝ,V2) 𝓘(ℝ,DD) (fun (a : V2) (j : Fin 2)=>Circle.exp (a j)) 0 :
    V2→L[ℝ]DD) (Pi.single i 1))=actualToricAngularDualCoordinates (f p) i
  rw [he]
  exact (actual_toric_angular_dual_coordinates_apply (f p) i).symm

variable [TopologicalSpace M] [T2Space M] [ChartedSpace (RealCoordinates 4) M]
  [IsManifold 𝓘(ℝ,RealCoordinates 4) ∞ M] [Nonempty M] [PreconnectedSpace M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (CircleProductModel (Fin 2)→L[ℝ]ℝ)]
  [BorelSpace (CircleProductModel (Fin 2)→L[ℝ]ℝ)]

def rawBad (f : M→TD) : Set TD :=
  f '' {p | ¬Surjective (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,TD) f p : E4→L[ℝ]TD)}

/-- The literal source measure above the original bad VALUE set
is removed only after properness and the true finite kernel. -/
theorem raw_actual_source_same_measure_above_regular_values
    (ψ : SmoothAction DD GG E4 M) (w : SymplecticForm E4 M) (η : LiouvilleMeasure (n:=2) w)
    (f : M→TD) (hm : IsMomentMap ψ w f) (hP : IsProperMap f)
    (hF : Finite (actualGlobalSmoothActionKernel ψ)) :
    η.measure.restrict (f ⁻¹' (rawBad f)ᶜ)=η.measure :=
  actual_toric_proper_finite_kernel_Liouville_regular_value_source (I:=Fin 2) (n:=2) f hm η hP hF

variable [CompactSpace M]

/-- Same actual rank-two source in dimension four, actual angles,
arbitrary Borel tests, and the actual compact total toReal volume.
The input free/single-orbit property is spelled out directly. -/
theorem raw_compact_effective_rank_two_angular_Borel_and_real_volume
    (ψ : SmoothAction DD GG E4 M) (w : SymplecticForm E4 M) (η : LiouvilleMeasure (n:=2) w)
    (f : M→TD) (hm : IsMomentMap ψ w f) (hs : ψ.IsSymplectic w)
    (hEff : ∀ g : GG,(∀ p : M,ψ.action g p=p)→g=1)
    (hGeom : ∀ p : M,f p∉rawBad f→
      (∀ g : GG,ψ.action g p=p→g=1) ∧
      ∀ x : M,f x=f p→∃ a : GG,ψ.action a p=x)
    (A : Set V2) (hA : MeasurableSet A) :
    η.measure ((rawRankTwoAngle f) ⁻¹' A) =
      ENNReal.ofReal ((2*Real.pi)^2) * volume (A∩range (rawRankTwoAngle f)) ∧
    η.measure univ < (⊤:ℝ≥0∞) ∧
    (η.measure univ).toReal = (2*Real.pi)^2 * (volume (range (rawRankTwoAngle f))).toReal := by
  have hG : ActualToricFreeSingleOrbitsOn (I:=Fin 2) (n:=2) ψ f
      (actualMomentCriticalValueSet (E:=E4) f)ᶜ := by
    intro p hp
    obtain ⟨hf,ho⟩ := hGeom p hp
    refine ⟨le_antisymm (fun g hg=>Subgroup.mem_bot.mpr (hf g hg)) bot_le,ho⟩
  have hP := hm.smooth.continuous.isProperMap
  have hF := actual_toric_original_kernel_finite_of_effective (I:=Fin 2) (n:=2) (ψ:=ψ) hEff
  rw [raw_rank_two_angle_eq f]
  constructor
  · exact actual_toric_proper_original_angular_mass_each_Borel (I:=Fin 2) (n:=2)
      f hm hs η rfl hP hF hG A hA
  · exact actual_toric_compact_effective_original_angular_volume (I:=Fin 2) (n:=2)
      f hm hs η rfl hEff hG

#print axioms raw_actual_source_same_measure_above_regular_values
#print axioms raw_compact_effective_rank_two_angular_Borel_and_real_volume
end CannasHarness.Smooth.Ch30ToricConditional.Raw
