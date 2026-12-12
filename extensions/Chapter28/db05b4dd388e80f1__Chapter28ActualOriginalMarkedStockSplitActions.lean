import CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit
import CannasHarness.Chapter28ActualOriginalMarkedSliceFaithful

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualOriginalMarkedStockSplitActions
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit
open CannasHarness.Chapter28ActualMarkedIntegerBasisTorusEquivalence
open CannasHarness.Chapter28ActualOriginalMarkedSliceFaithful
open CannasHarness.Chapter29StandardCircleProductManifold

variable {n : ℕ} {I J : Type}

def actualStockLeftCirclePartHom : (I→Circle)→*((I⊕J)→Circle) where
  toFun := stockLeftCirclePart
  map_one' := by funext k;cases k <;> rfl
  map_mul' a b := by funext k;cases k <;> simp [stockLeftCirclePart]

def actualStockRightCirclePartHom : (J→Circle)→*((I⊕J)→Circle) where
  toFun := stockRightCirclePart
  map_one' := by funext k;cases k <;> rfl
  map_mul' a b := by funext k;cases k <;> simp [stockRightCirclePart]

variable [Fintype I] [Fintype J] [DecidableEq (I⊕J)]
local notation "IL" => 𝓘(ℝ,CircleProductModel I)
local notation "IR" => 𝓘(ℝ,CircleProductModel J)
local notation "IP" => 𝓘(ℝ,CircleProductModel (I⊕J))
local notation "IT" => 𝓘(ℝ,CircleProductModel (Fin n))
local instance stockL : ChartedSpace (CircleProductModel I) (I→Circle) :=
  standardCircleProductChartedSpace I
local instance stockR : ChartedSpace (CircleProductModel J) (J→Circle) :=
  standardCircleProductChartedSpace J
local instance stockP : ChartedSpace (CircleProductModel (I⊕J)) ((I⊕J)→Circle) :=
  standardCircleProductChartedSpace (I⊕J)
local instance stockT : ChartedSpace (CircleProductModel (Fin n)) (Fin n→Circle) :=
  standardCircleProductChartedSpace (Fin n)

omit [DecidableEq (I⊕J)] in
theorem actualStockLeftCirclePart_smooth :
    ContMDiff IL IP ∞ (stockLeftCirclePart (I:=I) (J:=J)) := by
  apply standardCircleProduct_contMDiff_of_coords
  intro i
  cases i with
  | inl i => exact standardCircleProduct_eval_contMDiff I i
  | inr j => exact contMDiff_const

omit [DecidableEq (I⊕J)] in
theorem actualStockRightCirclePart_smooth :
    ContMDiff IR IP ∞ (stockRightCirclePart (I:=I) (J:=J)) := by
  apply standardCircleProduct_contMDiff_of_coords
  intro i
  cases i with
  | inl i => exact contMDiff_const
  | inr j => exact standardCircleProduct_eval_contMDiff J j

variable (basis : Basis (I⊕J) ℤ (Fin n→ℤ))

def actualOriginalStockLeftMark : (I→Circle)→*(Fin n→Circle) :=
  (actualStockBasisTorusIso basis).toMonoidHom.comp actualStockLeftCirclePartHom

def actualOriginalStockRightMark : (J→Circle)→*(Fin n→Circle) :=
  (actualStockBasisTorusIso basis).toMonoidHom.comp actualStockRightCirclePartHom

local notation "ιₗ" => actualOriginalStockLeftMark basis
local notation "ιᵣ" => actualOriginalStockRightMark basis

theorem actualOriginalStockLeftMark_smooth : ContMDiff IL IT ∞ ιₗ :=
  (actualStockBasisTorusIso_smooth basis).comp actualStockLeftCirclePart_smooth

theorem actualOriginalStockRightMark_smooth : ContMDiff IR IT ∞ ιᵣ :=
  (actualStockBasisTorusIso_smooth basis).comp actualStockRightCirclePart_smooth

theorem actualOriginalStockLeftMark_injective : Injective ιₗ := by
  intro a b h
  have he : stockLeftCirclePart (J:=J) a=stockLeftCirclePart b :=
    (actualStockBasisTorusIso basis).injective h
  exact funext fun i↦congrFun he (Sum.inl i)

theorem actualOriginalStockRightMark_injective : Injective ιᵣ := by
  intro a b h
  have he : stockRightCirclePart (I:=I) a=stockRightCirclePart b :=
    (actualStockBasisTorusIso basis).injective h
  exact funext fun j↦congrFun he (Sum.inr j)

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable (φ : SmoothAction (CircleProductModel (Fin n)) (Fin n→Circle) E M)

/-- Actual restricted original actions in the SAME fixed ambient
stock torus, not supplied independent model actions. -/
def actualOriginalStockMarkedLeftAction : SmoothAction (CircleProductModel I) (I→Circle) E M :=
  actualMarkedSubgroupAction φ (ιₗ) (actualOriginalStockLeftMark_smooth basis)

def actualOriginalStockMarkedRightAction : SmoothAction (CircleProductModel J) (J→Circle) E M :=
  actualMarkedSubgroupAction φ (ιᵣ) (actualOriginalStockRightMark_smooth basis)

local notation "φₗ" => actualOriginalStockMarkedLeftAction basis φ
local notation "φᵣ" => actualOriginalStockMarkedRightAction basis φ

theorem actualOriginalStockMarkedActions_commute (h : I→Circle) (l : J→Circle) (x : M) :
    (φₗ).action h ((φᵣ).action l x)=(φᵣ).action l ((φₗ).action h x) := by
  change φ.action (ιₗ h) (φ.action (ιᵣ l) x)=φ.action (ιᵣ l) (φ.action (ιₗ h) x)
  rw [←φ.mul,←φ.mul,mul_comm]

theorem actualOriginalStockMarkedLeftAction_fixed (p : M)
    (hH : range (ιₗ)=(φ.stabilizer p : Set (Fin n→Circle))) :
    ∀ h : I→Circle,(φₗ).action h p=p := by
  intro h
  have hh : ιₗ h∈(φ.stabilizer p : Set (Fin n→Circle)) := hH ▸ mem_range_self h
  exact hh

/-- The actual free-complement orbit map is injective at the SAME
original orbit point, when the marked left factor is the actual
full stabilizer. No differential-rank or embedded-orbit premise. -/
theorem actualOriginalStockMarkedRightOrbit_injective (p : M)
    (hH : range (ιₗ)=(φ.stabilizer p : Set (Fin n→Circle))) :
    Injective (fun l : J→Circle↦(φᵣ).action l p) := by
  intro a b he
  change φ.action (ιᵣ a) p=φ.action (ιᵣ b) p at he
  have hm : ιᵣ (a⁻¹*b)∈(φ.stabilizer p : Set (Fin n→Circle)) := by
    change φ.action (ιᵣ (a⁻¹*b)) p=p
    rw [map_mul,map_inv,φ.mul,←he,←φ.mul,inv_mul_cancel,φ.one]
  obtain ⟨h,hh⟩ := hH.symm ▸ hm
  have hh' : stockLeftCirclePart h=stockRightCirclePart (a⁻¹*b) :=
    (actualStockBasisTorusIso basis).injective hh
  have hb : a⁻¹*b=1 := funext fun j↦(congrFun hh' (Sum.inr j)).symm
  exact inv_mul_eq_one.mp hb

end CannasHarness.Chapter28ActualOriginalMarkedStockSplitActions
