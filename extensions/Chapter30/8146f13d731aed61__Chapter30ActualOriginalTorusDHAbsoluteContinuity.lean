import CannasHarness.Chapter30ActualDHFromRankNull
import CannasHarness.Chapter30ActualTorusCriticalLiouvilleNull
import CannasHarness.Chapter27ActualNativePeriodizationJet

/-! Absolute continuity of the WHOLE native original effective
torus DH measure, in every true dual coordinate system and in the
literal period-one product coordinates. This proves the measure-
theoretic absolute-continuity clause, not orbifold polynomiality. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology MeasureTheory Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch27MorseFixed Ch27HigherRank Ch27IntegerSubtorus
open Ch27NativeMomentRegularity Ch27GeneralConvexity
open CannasHarness.Chapter29StandardCircleProductManifold

variable {n : ℕ} {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "E" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,E)
local notation "TD" => (CircleProductModel I →L[ℝ] ℝ)
local notation "ITD" => 𝓘(ℝ,TD)

section Coordinates
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
local notation "IF" => 𝓘(ℝ,F)

/-- No freeness, quotient, properness, local polynomial, or supplied
rank-generic condition. The original native dual is merely expressed
in an arbitrary exact real linear equivalent coordinate system. -/
theorem actual_effective_original_torus_DH_absolutelyContinuous_in_dual_coordinates
    (T : TD ≃L[ℝ] F) (ν : Measure F) [Measure.IsAddHaarMeasure ν] :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I→Circle) E M)
      (w : SymplecticForm E M) (η : LiouvilleMeasure (n:=n) w)
      (μ : M→TD), IsMomentMap ψ w μ →
      (∀ g : I→Circle, (∀ p : M, ψ.action g p=p) → g=1) →
      duistermaatHeckmanMeasure η (fun p => T (μ p)) ≪ ν := by
  letI := standardCircleProductChartedSpace I
  intro ψ w η μ hμ hEff
  let f : M→F := T ∘ μ
  have hT : ContMDiff ITD IF ∞ T := T.contDiff.contMDiff
  have hf : ContMDiff IE IF ∞ f := hT.comp hμ.smooth
  refine actual_book_DH_absolutelyContinuous_of_rank_deficient_source_null w η ν f hf ?_
  apply measure_mono_null _ (actual_effective_original_torus_critical_source_liouville_null ψ w η μ hμ hEff)
  intro p hp hS
  apply hp
  let A : E→L[ℝ]F := mfderiv IE IF f p
  have hD : A=T.toContinuousLinearMap.comp (mfderiv IE ITD μ p) := by
    change mfderiv IE IF (T ∘ μ) p=_
    rw [mfderiv_comp p (hT.mdifferentiableAt (by simp)) (hμ.smooth.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv]
    exact congrArg (fun L : TD→L[ℝ]F => L.comp (mfderiv IE ITD μ p))
      T.toContinuousLinearMap.fderiv
  change Surjective A
  rw [hD]
  exact T.surjective.comp hS
end Coordinates

section PeriodOne
/-- Coordinates of the true dual using the actual period-one native
jet and the canonical integral-coordinate basis, not arbitrary
standard chart coordinates of the circle. -/
def actualBookTorusDualCoordinates : TD ≃L[ℝ] (I→ℝ) := by
  let J : (I→ℝ) ≃L[ℝ] CircleProductModel I :=
    (LinearEquiv.ofBijective (actualNativePeriodizationJet (I:=I)).toLinearMap
      actual_native_periodization_jet_bijective).toContinuousLinearEquiv
  let A : TD→L[ℝ](I→ℝ) :=
    ContinuousLinearMap.pi (fun i => ContinuousLinearMap.apply ℝ ℝ (J (Pi.single i 1)))
  have hSpan (v : I→ℝ) : ∑ i, v i • Pi.single i (1:ℝ)=v := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  have hBij : Bijective A := by
    constructor
    · intro a b hab
      apply ContinuousLinearMap.ext
      intro z
      obtain ⟨v,rfl⟩ := J.surjective z
      have ha (i : I) : a (J (Pi.single i 1))=b (J (Pi.single i 1)) :=
        congrFun hab i
      calc
        a (J v)=a (J (∑ i, v i • Pi.single i (1:ℝ))) := congrArg (a ∘ J) (hSpan v).symm
        _=b (J (∑ i, v i • Pi.single i (1:ℝ))) := by
          simp only [map_sum,map_smul,ha]
        _=b (J v) := congrArg (b ∘ J) (hSpan v)
    · intro x
      let B : (I→ℝ)→L[ℝ]ℝ := ∑ i, x i • ContinuousLinearMap.proj i
      refine ⟨B.comp J.symm.toContinuousLinearMap,?_⟩
      funext i
      change B (J.symm (J (Pi.single i 1)))=x i
      rw [J.symm_apply_apply]
      simp only [B,sum_apply,smul_apply,
        ContinuousLinearMap.proj_apply,smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
  exact (LinearEquiv.ofBijective A.toLinearMap hBij).toContinuousLinearEquiv

@[simp] theorem actual_book_torus_dual_coordinates_apply (ℓ : TD) (i : I) :
    actualBookTorusDualCoordinates ℓ i=ℓ (actualNativePeriodizationJet (Pi.single i 1)) := rfl

/-- Literal period-one book coordinates and ordinary product Lebesgue.
Includes rank zero by the native Haar convention. No finite-stabilizer
polynomial is asserted. -/
theorem actual_effective_book_torus_DH_absolutelyContinuous :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I→Circle) E M)
      (w : SymplecticForm E M) (η : LiouvilleMeasure (n:=n) w)
      (μ : M→TD), IsMomentMap ψ w μ →
      (∀ g : I→Circle, (∀ p : M, ψ.action g p=p) → g=1) →
      duistermaatHeckmanMeasure η (fun p => actualBookTorusDualCoordinates (μ p)) ≪
        (volume : Measure (I→ℝ)) := by
  letI := standardCircleProductChartedSpace I
  intro ψ w η μ hμ hEff
  exact actual_effective_original_torus_DH_absolutelyContinuous_in_dual_coordinates
    (I:=I) (F:=I→ℝ) actualBookTorusDualCoordinates (volume : Measure (I→ℝ)) ψ w η μ hμ hEff
end PeriodOne

#print axioms actual_effective_original_torus_DH_absolutelyContinuous_in_dual_coordinates
#print axioms actual_book_torus_dual_coordinates_apply
#print axioms actual_effective_book_torus_DH_absolutelyContinuous
end CannasHarness.Smooth.Ch30BookCircle
