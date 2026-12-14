import CannasHarness.Chapter29LiteralBookAdditiveFaceOpenQuotient
import CannasHarness.Chapter29LiteralBookDiscretePeriodKernel

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookPeriodSmallCube

open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookDiscretePeriodKernel
open CannasHarness.Chapter29LiteralBookAdditiveFaceOpenQuotient

variable {K F : Type} [Fintype K]
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) → ℝ)

local notation "W" => literalBookActiveRealSpace normal bound rows q
local notation "Qr" => ((K → ℝ) ⧸ W)
local notation "Qt" => literalBookAdditiveFaceQuotient normal bound rows q
local notation "ρ" => literalBookRealFacePeriodization normal bound rows q
local notation "Dρ" => (ρ).ker

variable {U J : Type} [Fintype U] [Fintype J]
variable (B : Module.Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hIdx : ∀ i, idx i ∈ rows)
  (hRow : ∀ i, B (Sum.inl i) = normal (idx i))
  (hActive : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hCover : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

local notation "EH" => literalBookRealQuotientComplementContinuousEquiv normal bound rows q B idx hIdx hRow hActive hCover

/-- The actual open cube in the original real quotient, in the
coordinates of this very complement. Its side length is twice r. -/
def literalBookPeriodSmallCube (a : Qr) (r : ℝ) : Set Qr :=
  {x | ∀ j : J, |EH x j - EH a j| < r}

local notation "C" => literalBookPeriodSmallCube normal bound rows q B idx hIdx hRow hActive hCover

theorem literalBookPeriodSmallCube_coord_iff (a x : Qr) (r : ℝ) :
    x ∈ C a r ↔ ∀ j : J, EH x j ∈ Ioo (EH a j - r) (EH a j + r) := by
  change (∀ j : J, |EH x j - EH a j| < r) ↔ _
  refine forall_congr' fun j => ?_
  change |EH x j - EH a j| < r ↔ EH a j - r < EH x j ∧ EH x j < EH a j + r
  rw [abs_lt]
  constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith

theorem literalBookPeriodSmallCube_isOpen (a : Qr) (r : ℝ) : IsOpen (C a r) := by
  let I : J → Set ℝ := fun j => Ioo (EH a j - r) (EH a j + r)
  have h : C a r = (EH : Qr → (J → ℝ)) ⁻¹' (univ.pi I) := by
    ext x
    rw [literalBookPeriodSmallCube_coord_iff]
    simp [I]
  rw [h]
  exact (isOpen_set_pi Set.finite_univ fun j _ => isOpen_Ioo).preimage (EH).continuous

theorem literalBookPeriodSmallCube_center_mem (a : Qr) {r : ℝ} (hr : 0 < r) :
    a ∈ C a r := by
  intro j
  simpa only [sub_self,abs_zero] using hr

/-- The true period map is injective on this literal cube; the
numerical bound ensures the side length is less than one half. -/
theorem literalBookPeriodSmallCube_injOn (a : Qr) {r : ℝ} (hr : r < 1 / 4) :
    InjOn ρ (C a r) := by
  intro x hx y hy heq
  have hker : x - y ∈ Dρ := by
    change ρ (x-y) = 0
    rw [map_sub, heq, sub_self]
  have him : EH (x-y) ∈ (EH : Qr → (J → ℝ)) '' ((Dρ) : Set Qr) :=
    ⟨x-y,hker,rfl⟩
  rw [literalBookAdditivePeriodKernel_actual_coordinate_image] at him
  obtain ⟨n,hn⟩ := him
  apply (EH).injective
  funext j
  obtain ⟨hx₁,hx₂⟩ := abs_lt.mp (show |EH x j - EH a j| < r from hx j)
  obtain ⟨hy₁,hy₂⟩ := abs_lt.mp (show |EH y j - EH a j| < r from hy j)
  have hnear : |EH x j - EH y j| < 1 :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  have hn' : (n j : ℝ) = EH x j - EH y j := by
    have hnj := congrFun hn j
    change (n j : ℝ) = EH (x-y) j at hnj
    simpa only [map_sub, Pi.sub_apply] using hnj
  rw [← hn', ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hnear
  exact sub_eq_zero.mp (hn'.symm.trans (by rw [hnear,Int.cast_zero]))

/-- The actual target neighborhood is the image under the original ρ. -/
def literalBookPeriodCubeTarget (a : Qr) (r : ℝ) : Set Qt :=
  ρ '' C a r

local notation "V" => literalBookPeriodCubeTarget normal bound rows q B idx hIdx hRow hActive hCover

theorem literalBookPeriodCubeTarget_isOpen (a : Qr) (r : ℝ) : IsOpen (V a r) :=
  (literalBookRealFacePeriodization_isOpenQuotientMap normal bound rows q).isOpenMap _
    (literalBookPeriodSmallCube_isOpen normal bound rows q B idx hIdx hRow hActive hCover a r)

theorem literalBookPeriodCubeTarget_center_mem (a : Qr) {r : ℝ} (hr : 0 < r) :
    ρ a ∈ V a r :=
  mem_image_of_mem ρ (literalBookPeriodSmallCube_center_mem normal bound rows q B idx hIdx hRow hActive hCover a hr)

#print axioms literalBookPeriodSmallCube_coord_iff
#print axioms literalBookPeriodSmallCube_isOpen
#print axioms literalBookPeriodSmallCube_center_mem
#print axioms literalBookPeriodSmallCube_injOn
#print axioms literalBookPeriodCubeTarget_isOpen
#print axioms literalBookPeriodCubeTarget_center_mem
end CannasHarness.Chapter29LiteralBookPeriodSmallCube
