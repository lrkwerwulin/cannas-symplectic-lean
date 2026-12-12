import CannasHarness.Chapter30ActualUnitPeriodCircleHaar
import CannasHarness.Chapter28ActualStockPeriodExponentialJet
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! On the original full stock torus, each product of genuine
marked unit periods pushes exactly to probability Haar. The Lie
basis is transported by the actual period-one derivative, so the
identity uses the same Haar scale as the phase coarea formula. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory MeasureTheory.Measure Module
open scoped ContDiff Manifold ENNReal CannasHarness.Smooth.Ch30ActualPhaseHaar
namespace CannasHarness.Smooth.Ch30ActualPhaseHaar
open Ch27ClosedLiftLattice
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I : Type} [Fintype I]
local notation "V" => (I→ℝ)
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)

def actualMarkedPeriodBox (t : V) : Set V :=
  univ.pi (fun i=>Ioc (t i) (t i+1))

theorem actual_marked_period_box_measurable (t : V) :
    MeasurableSet (actualMarkedPeriodBox t) :=
  MeasurableSet.univ_pi fun _=>measurableSet_Ioc

def actualStockPhaseHaar : Measure G :=
  Measure.pi (fun _ : I=>actualUnitPeriodCircleMeasure)

instance actualStockPhaseHaar_probability : IsProbabilityMeasure (actualStockPhaseHaar (I:=I)) := by
  unfold actualStockPhaseHaar
  infer_instance

instance actualStockPhaseHaar_haar : IsHaarMeasure (actualStockPhaseHaar (I:=I)) := by
  letI : IsMulLeftInvariant (actualStockPhaseHaar (I:=I)) := by
    unfold actualStockPhaseHaar
    infer_instance
  apply isHaarMeasure_of_isCompact_nonempty_interior (actualStockPhaseHaar (I:=I)) univ
    isCompact_univ (by simp) (by simp) (by simp)

theorem actual_stock_phase_haar_eq_probability_haar :
    actualStockPhaseHaar (I:=I)=haarMeasure (⊤ : PositiveCompacts G) := by
  letI : IsProbabilityMeasure (haarMeasure (⊤ : PositiveCompacts G)) := ⟨haarMeasure_self⟩
  exact isHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem actual_stock_period_box_pushforward (t : V) :
    Measure.map actualTorusPeriodization (volume.restrict (actualMarkedPeriodBox t))=
      actualStockPhaseHaar (I:=I) := by
  let ν (i : I) := (volume : Measure ℝ).restrict (Ioc (t i) (t i+1))
  have hν (i : I) : Measure.map periodOneCircle (ν i)=actualUnitPeriodCircleMeasure :=
    actual_unit_period_circle_shifted_cell (t i)
  letI (i : I) : SigmaFinite (Measure.map periodOneCircle (ν i)) := by
    rw [hν]
    infer_instance
  rw [MeasureTheory.volume_pi,actualMarkedPeriodBox,Measure.restrict_pi_pi]
  change (Measure.pi ν).map (fun (x : V) i => periodOneCircle (x i))=_
  rw [Measure.pi_map_pi (fun _=>actual_period_one_circle_continuous.measurable.aemeasurable)]
  simp only [hν,actualStockPhaseHaar]

/-- The original Lie model receives the genuine lattice basis by
the native exponential derivative, including its signed 2π. -/
def actualStockMarkedPhaseJet : V≃L[ℝ]D :=
  (LinearEquiv.ofBijective (actualStockPeriodExponentialJet (K:=I)).toLinearMap
    actualStockPeriodExponentialJet_bijective).toContinuousLinearEquiv

def actualStockMarkedPhaseBasis : Basis I ℝ D := by
  classical
  exact (Pi.basisFun ℝ I).map actualStockMarkedPhaseJet.toLinearEquiv

def actualStockMarkedPhase (x : D) : G :=
  actualStockPeriodExp (actualStockMarkedPhaseJet.symm x)

def actualStockMarkedLieBox (t : V) : Set D :=
  actualStockMarkedPhaseJet '' actualMarkedPeriodBox t

theorem actual_stock_marked_haar_from_real_volume :
    Measure.map (actualStockMarkedPhaseJet (I:=I)) (volume : Measure V) =
      (actualStockMarkedPhaseBasis (I:=I)).addHaar := by
  classical
  have h : (Pi.basisFun ℝ I).addHaar=(volume : Measure V) := by
    rw [Basis.addHaar_def,Basis.parallelepiped_basisFun,addHaarMeasure_eq_volume_pi]
  rw [←h,Basis.map_addHaar]
  rfl

theorem actual_stock_phase_marked_basis_period_box_pushforward (t : V) :
    Measure.map (actualStockMarkedPhase (I:=I))
        (actualStockMarkedPhaseBasis.addHaar.restrict (actualStockMarkedLieBox t)) =
      haarMeasure (⊤ : PositiveCompacts G) := by
  let L := actualStockMarkedPhaseJet (I:=I)
  let A := actualMarkedPeriodBox t
  let f := actualStockMarkedPhase (I:=I)
  have hA := actual_marked_period_box_measurable t
  have hLA : MeasurableSet (L '' A) :=
    L.toHomeomorph.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hA
  have hEq : L ⁻¹'(L '' A)=A := L.injective.preimage_image A
  have hL := L.continuous.measurable
  have hf : Measurable f :=
    actualTorusPeriodization_continuous.measurable.comp L.symm.continuous.measurable
  have hg : f ∘ (L : V→D) = actualTorusPeriodization (I:=I) := by
    funext x
    change actualStockPeriodExp (L.symm (L x))=actualTorusPeriodization x
    rw [L.symm_apply_apply]
    rfl
  change Measure.map f (actualStockMarkedPhaseBasis.addHaar.restrict (L '' A)) = _
  rw [←actual_stock_marked_haar_from_real_volume,Measure.restrict_map hL hLA,hEq,
    Measure.map_map hf hL,hg,actual_stock_period_box_pushforward,actual_stock_phase_haar_eq_probability_haar]

theorem actual_period_one_circle_inj_on_half_open_unit (t : ℝ) :
    InjOn periodOneCircle (Ioc t (t+1)) := by
  intro x hx y hy h
  have he : Circle.exp (2*Real.pi*x)=Circle.exp (2*Real.pi*y) := h
  obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp he
  have hh : x=y+(k:ℝ) := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero : (2*Real.pi:ℝ)≠0)
    rw [hk]
    ring
  have hu : (k:ℝ)<1 := by linarith [hx.2,hy.1]
  have hl : (-1:ℝ)<(k:ℝ) := by linarith [hx.1,hy.2]
  have hk₁ : k<1 := by exact_mod_cast hu
  have hk₂ : -1<k := by exact_mod_cast hl
  have hk₀ : k=0 := by omega
  simpa [hk₀] using hh

theorem actual_stock_marked_phase_inj_on_period_box (t : V) :
    InjOn actualStockMarkedPhase (actualStockMarkedLieBox t) := by
  let L := actualStockMarkedPhaseJet (I:=I)
  intro x hx y hy h
  obtain ⟨x',hx',rfl⟩ := hx
  obtain ⟨y',hy',rfl⟩ := hy
  apply congrArg L
  funext j
  have hCoord : periodOneCircle (x' j)=periodOneCircle (y' j) := by
    have he := congrFun h j
    change actualStockPeriodExp (L.symm (L x')) j=actualStockPeriodExp (L.symm (L y')) j at he
    rw [L.symm_apply_apply,L.symm_apply_apply] at he
    exact he
  exact actual_period_one_circle_inj_on_half_open_unit (t j)
    (hx' j (mem_univ j)) (hy' j (mem_univ j)) hCoord

/-- No multiple-cover correction is present on one genuine
period box: for every measurable image of a Borel piece the
period-representative inverse image inside that box is exactly
the piece itself, including the specified half-open endpoints. -/
theorem actual_stock_marked_phase_probability_haar_Borel_image
    (t : V) (A : Set D) (hA : A⊆actualStockMarkedLieBox t)
    (hImage : MeasurableSet (actualStockMarkedPhase '' A)) :
    (haarMeasure (⊤ : PositiveCompacts G)) (actualStockMarkedPhase '' A) =
      (actualStockMarkedPhaseBasis (I:=I)).addHaar A := by
  let f := actualStockMarkedPhase (I:=I)
  let L := actualStockMarkedPhaseJet (I:=I)
  let H := actualStockMarkedLieBox t
  have hf : Measurable f :=
    actualTorusPeriodization_continuous.measurable.comp L.symm.continuous.measurable
  have hEq : f ⁻¹' (f '' A) ∩ H = A := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,he⟩,hx⟩
      exact (actual_stock_marked_phase_inj_on_period_box t (hA hy) hx he) ▸ hy
    · intro hx
      exact ⟨⟨x,hx,rfl⟩,hA hx⟩
  rw [←actual_stock_phase_marked_basis_period_box_pushforward t,
    Measure.map_apply hf hImage,Measure.restrict_apply (hf hImage),hEq]

#print axioms actual_stock_phase_haar_eq_probability_haar
#print axioms actual_stock_period_box_pushforward
#print axioms actualStockMarkedPhaseJet
#print axioms actual_stock_marked_haar_from_real_volume
#print axioms actual_stock_phase_marked_basis_period_box_pushforward
#print axioms actual_stock_marked_phase_inj_on_period_box
#print axioms actual_stock_marked_phase_probability_haar_Borel_image
end CannasHarness.Smooth.Ch30ActualPhaseHaar
