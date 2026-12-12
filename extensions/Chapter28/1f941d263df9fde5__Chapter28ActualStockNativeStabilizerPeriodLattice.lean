import CannasHarness.Chapter28ActualStockStabilizerNativeKernel
import CannasHarness.Chapter28StockProperPeriodSaturation
import CannasHarness.Chapter28ActualFaithfulIntegerTorusLattice
import CannasHarness.Chapter28ActualStockAmbientPrimitiveCurveMatching

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualStockNativeStabilizerPeriodLattice
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28ActualStockStabilizerNativeKernel
open CannasHarness.Chapter28ActualFaithfulIntegerTorusLattice
open CannasHarness.Chapter28StockProperPeriodSaturation
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualStockAmbientPrimitiveCurveMatching
open CannasHarness.Chapter29StandardCircleProductManifold

variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "T" => (Fin n→Circle)
local notation "B" => CircleProductModel (Fin n)
local notation "Iᵀ" => 𝓘(ℝ,B)
local notation "Iᴿ" => 𝓘(ℝ,ℝ)
local instance stockCharts : ChartedSpace B T := standardCircleProductChartedSpace (Fin n)
variable (ψ : SmoothAction (CircleProductModel (Fin n)) (Fin n→Circle) E M) (p : M)

local notation "P" => fullRealLineSpace (actualTorusClosedLift (ψ.stabilizer p))
local notation "K" => (actualOriginalStockOrbitJet ψ p).ker
local notation "C" => actualOriginalStockStabilizerKernelEquiv ψ p

/-- Native orbit-kernel direction's genuine unit-time return, in the
SAME ambient stock torus and period-one chart. -/
def actualOriginalStockNativeUnitReturnHom : K→+Additive T where
  toFun v := Additive.ofMul (actualTorusPeriodization ((C).symm v).val)
  map_zero' := by
    change actualTorusPeriodization ((C).symm 0).val=1
    rw [map_zero,Submodule.coe_zero,actualTorusPeriodization_zero]
  map_add' v w := by
    change actualTorusPeriodization ((C).symm (v+w)).val=
      actualTorusPeriodization ((C).symm v).val*actualTorusPeriodization ((C).symm w).val
    rw [map_add]
    exact actualTorusPeriodization_add _ _

/-- Exact actual stock unit-return subgroup inside the original
native tangent kernel, with its canonical integer module. -/
def actualOriginalStockNativePeriodLattice : Submodule ℤ K :=
  (actualOriginalStockNativeUnitReturnHom ψ p).ker.toIntSubmodule

local notation "L" => actualOriginalStockNativePeriodLattice ψ p

theorem actualOriginalStockNativePeriodLattice_mem (v : K) :
    v∈L ↔ actualTorusPeriodization ((C).symm v).val=1 := Iff.rfl

theorem actualOriginalStockNativePeriodLattice_integerCoordinates (v : K) :
    v∈L ↔ ∃ z : Fin n→ℤ,stockIntegralPeriodCast z=((C).symm v).val :=
  (actualOriginalStockNativePeriodLattice_mem ψ p v).trans
    (actualPeriodization_one_exact_integer_lift ((C).symm v).val)

/-- Cast an exact ambient integral stabilizer vector into the exact
native unit-period lattice, not an independently chosen real basis. -/
def actualOriginalStockIntegralPeriodIntoNative :
    stockProperPeriodSubmodule P→ₗ[ℤ]L := by
  let S := stockProperPeriodSubmodule P
  let c : S→ₗ[ℤ]P :=
    (stockIntegralPeriodCast.comp S.subtype).codRestrict ((P).restrictScalars ℤ) (fun x↦x.property)
  let f : S→ₗ[ℤ]K := ((C).restrictScalars ℤ).toLinearMap.comp c
  refine f.codRestrict L ?_
  intro x
  rw [actualOriginalStockNativePeriodLattice_mem]
  change actualTorusPeriodization ((C).symm ((C) (c x))).val=1
  rw [LinearEquiv.symm_apply_apply]
  exact actualTorusPeriodization_integer x.val

theorem actualOriginalStockIntegralPeriodIntoNative_read
    (z : stockProperPeriodSubmodule P) :
    ((C).symm (actualOriginalStockIntegralPeriodIntoNative ψ p z).val).val=
      stockIntegralPeriodCast z.val := by
  change ((C).symm ((C) ⟨stockIntegralPeriodCast z.val,z.property⟩)).val=_
  rw [LinearEquiv.symm_apply_apply]

/-- Actual integer lattice isomorphism: every native return vector
comes from one integral vector of the true original ambient torus,
and not only from a real vector in the span. -/
def actualOriginalStockIntegralPeriodEquiv :
    stockProperPeriodSubmodule P≃ₗ[ℤ]L := by
  let f := actualOriginalStockIntegralPeriodIntoNative ψ p
  refine LinearEquiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    apply Subtype.ext
    apply stockIntegralPeriodCast_injective
    exact (actualOriginalStockIntegralPeriodIntoNative_read ψ p a).symm.trans
      ((congrArg (fun y : L↦((C).symm y.val).val) h).trans
        (actualOriginalStockIntegralPeriodIntoNative_read ψ p b))
  · intro y
    obtain ⟨z,hz⟩ := (actualOriginalStockNativePeriodLattice_integerCoordinates ψ p y.val).mp y.property
    have hzP : z∈stockProperPeriodSubmodule P :=
      (stockProperPeriodSubmodule_mem P z).mpr (hz.symm ▸ ((C).symm y.val).property)
    refine ⟨⟨z,hzP⟩,?_⟩
    apply Subtype.ext
    apply (C).symm.injective
    apply Subtype.ext
    exact (actualOriginalStockIntegralPeriodIntoNative_read ψ p ⟨z,hzP⟩).trans hz

theorem actualOriginalStockIntegralPeriodEquiv_native_val (z : stockProperPeriodSubmodule P) :
    ((actualOriginalStockIntegralPeriodEquiv ψ p z).val).val=
      actualStockPeriodExponentialJet (stockIntegralPeriodCast z.val) := rfl

/-- Any already-constructed intrinsic stabilizer curve with
the true original initial native velocity is literally this
ambient stock period line at ALL times, including the endpoint. -/
theorem actualOriginalStockIntrinsicPeriodCurve_eq
    (v : K) (γ : ℝ→↥(ψ.stabilizer p)) (h0 : γ 0=1)
    (hM : ∀ t s,γ (t+s)=γ t*γ s)
    (hJ : HasMFDerivAt Iᴿ Iᵀ (fun t↦(γ t).val) 0
      (ContinuousLinearMap.toSpanSingleton ℝ v.val)) :
    ∀ t : ℝ,(γ t).val=actualTorusPeriodization (t•((C).symm v).val) := by
  let x := (C).symm v
  have hV : actualStockPeriodExponentialJet x.val=v.val := by
    rw [←actualOriginalStockStabilizerKernelEquiv_val ψ p x]
    exact congrArg Subtype.val ((C).apply_symm_apply v)
  have hJ' : HasMFDerivAt Iᴿ Iᵀ (fun t↦(γ t).val) 0
      (ContinuousLinearMap.toSpanSingleton ℝ (actualStockPeriodExponentialJet x.val)) := by
    rwa [hV]
  have he := actualStockAmbientPrimitiveCurve_eq_stockPeriodLine x.val (fun t↦(γ t).val)
    (congrArg Subtype.val h0) (fun t s↦congrArg Subtype.val (hM t s)) hJ'
  intro t
  exact congrFun he t

/-- Exact period-lattice equality with any genuine constructed intrinsic
stabilizer exponential, by actual native curve uniqueness. -/
theorem actualOriginalStockIntrinsicPeriodLattice_eq
    (γ : K→ℝ→↥(ψ.stabilizer p)) (h0 : ∀ v,γ v 0=1)
    (hM : ∀ v t s,γ v (t+s)=γ v t*γ v s)
    (hJ : ∀ v,HasMFDerivAt Iᴿ Iᵀ (fun t↦(γ v t).val) 0
      (ContinuousLinearMap.toSpanSingleton ℝ v.val))
    (L' : Submodule ℤ K) (hL' : ∀v,v∈L' ↔ γ v 1=1) :
    L'=L := by
  ext v
  rw [hL',actualOriginalStockNativePeriodLattice_mem]
  have h := actualOriginalStockIntrinsicPeriodCurve_eq ψ p v (γ v) (h0 v) (hM v) (hJ v) 1
  rw [one_smul] at h
  constructor
  · intro he
    exact h.symm.trans (congrArg Subtype.val he)
  · intro he
    exact Subtype.ext (h.trans he)

end CannasHarness.Chapter28ActualStockNativeStabilizerPeriodLattice
