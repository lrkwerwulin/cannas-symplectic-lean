import CannasHarness.Chapter29LiteralBookPeriodSmallCube

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookPeriodCubeSheets

open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookDiscretePeriodKernel
open CannasHarness.Chapter29LiteralBookAdditiveFaceOpenQuotient
open CannasHarness.Chapter29LiteralBookPeriodSmallCube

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
local notation "C" => literalBookPeriodSmallCube normal bound rows q B idx hIdx hRow hActive hCover
local notation "V" => literalBookPeriodCubeTarget normal bound rows q B idx hIdx hRow hActive hCover

/-- The sheet indexed by an element of the actual period subgroup:
translate the original cube by that element in the original vector quotient. -/
def literalBookPeriodCubeSheet (a : Qr) (r : ℝ) (d : Dρ) : Set Qr :=
  (fun x : Qr => x + (d : Qr)) '' C a r

local notation "S" => literalBookPeriodCubeSheet normal bound rows q B idx hIdx hRow hActive hCover

omit [Fintype K] in
theorem literalBookPeriodization_add_actual_period (x : Qr) (d : Dρ) :
    ρ (x + (d : Qr)) = ρ x := by
  have hd : ρ (d : Qr) = 0 := d.property
  rw [map_add,hd,add_zero]

theorem literalBookPeriodCubeSheet_at_translated_center (a : Qr) (r : ℝ) (d : Dρ) :
    S a r d = C (a + (d : Qr)) r := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩ j
    change |EH (y + (d : Qr)) j - EH (a + (d : Qr)) j| < r
    rw [map_add,map_add,Pi.add_apply,Pi.add_apply,add_sub_add_right_eq_sub]
    exact hy j
  · intro hx
    refine ⟨x - (d : Qr), ?_, sub_add_cancel _ _⟩
    intro j
    have hj : |EH x j - EH (a + (d : Qr)) j| < r := hx j
    rw [map_add,Pi.add_apply] at hj
    rw [map_sub,Pi.sub_apply,sub_sub,add_comm (EH (d : Qr) j)]
    exact hj

theorem literalBookPeriodCubeSheet_isOpen (a : Qr) (r : ℝ) (d : Dρ) :
    IsOpen (S a r d) := by
  rw [literalBookPeriodCubeSheet_at_translated_center]
  exact literalBookPeriodSmallCube_isOpen normal bound rows q B idx hIdx hRow hActive hCover _ r

/-- Every point over the actual open image is on a sheet indexed by
the original kernel, and every translated sheet lies over the image. -/
theorem literalBookPeriodCubeTarget_preimage (a : Qr) (r : ℝ) :
    (ρ : Qr → Qt) ⁻¹' V a r = ⋃ d : Dρ, S a r d := by
  ext x
  constructor
  · intro hx
    obtain ⟨u,hu,he⟩ : ρ x ∈ ρ '' C a r := hx
    have hker : x - u ∈ Dρ := by
      change ρ (x - u) = 0
      rw [map_sub,he,sub_self]
    refine mem_iUnion.mpr ⟨⟨x-u,hker⟩,u,hu,?_⟩
    change u + (x - u) = x
    rw [add_comm,sub_add_cancel]
  · intro hx
    obtain ⟨d,hd⟩ := mem_iUnion.mp hx
    obtain ⟨u,hu,rfl⟩ := hd
    exact ⟨u,hu,(literalBookPeriodization_add_actual_period normal bound rows q u d).symm⟩

theorem literalBookPeriodCubeSheets_pairwise_disjoint (a : Qr) {r : ℝ} (hr : r < 1 / 4) :
    Pairwise (fun d e : Dρ => Disjoint (S a r d) (S a r e)) := by
  intro d e hne
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨u,hu,h₁⟩ := hx
  obtain ⟨v,hv,h₂⟩ := hy
  have h₃ : u + (d : Qr) = v + (e : Qr) := h₁.trans h₂.symm
  have h₄ : ρ u = ρ v := by
    simpa only [literalBookPeriodization_add_actual_period] using congrArg (ρ : Qr → Qt) h₃
  have h₅ := literalBookPeriodSmallCube_injOn normal bound rows q B idx hIdx hRow hActive hCover a hr hu hv h₄
  subst v
  exact hne (Subtype.ext (add_left_cancel h₃))

theorem literalBookPeriodCubeSheet_mapsTo (a : Qr) (r : ℝ) (d : Dρ) :
    MapsTo ρ (S a r d) (V a r) := by
  rintro x ⟨u,hu,rfl⟩
  exact ⟨u,hu,(literalBookPeriodization_add_actual_period normal bound rows q u d).symm⟩

/-- A genuine homeomorphism on each original sheet, whose forward
map is literally the restriction of ρ to that translated cube. -/
def literalBookPeriodCubeSheetHomeomorph (a : Qr) {r : ℝ} (hr : r < 1 / 4) (d : Dρ) :
    S a r d ≃ₜ V a r := by
  let hF := literalBookRealFacePeriodization_isOpenQuotientMap normal bound rows q
  have hm : ∀ x : S a r d, ρ (x : Qr) ∈ V a r :=
    fun x => literalBookPeriodCubeSheet_mapsTo normal bound rows q B idx hIdx hRow hActive hCover a r d x.property
  let f : S a r d → V a r := fun x => ⟨ρ (x : Qr),hm x⟩
  have hf : Bijective f := by
    constructor
    · intro x y h
      have hz : ρ (x : Qr) = ρ (y : Qr) := congrArg Subtype.val h
      obtain ⟨u,hu,h₁⟩ := x.property
      obtain ⟨v,hv,h₂⟩ := y.property
      have h₃ : ρ u = ρ v := by
        rw [← h₁, ← h₂, literalBookPeriodization_add_actual_period,
          literalBookPeriodization_add_actual_period] at hz
        exact hz
      have h₄ := literalBookPeriodSmallCube_injOn normal bound rows q B idx hIdx hRow hActive hCover a hr hu hv h₃
      apply Subtype.ext
      calc
        (x : Qr) = u + (d : Qr) := h₁.symm
        _ = v + (d : Qr) := congrArg (· + (d : Qr)) h₄
        _ = (y : Qr) := h₂
    · intro v
      obtain ⟨u,hu,he⟩ := v.property
      refine ⟨⟨u + (d : Qr),u,hu,rfl⟩,Subtype.ext ?_⟩
      change ρ (u + (d : Qr)) = (v : Qt)
      rw [literalBookPeriodization_add_actual_period]
      exact he
  exact (Equiv.ofBijective f hf).toHomeomorphOfContinuousOpen
    ((hF.continuous.comp continuous_subtype_val).codRestrict hm)
    ((hF.isOpenMap.restrict
      (literalBookPeriodCubeSheet_isOpen normal bound rows q B idx hIdx hRow hActive hCover a r d)).codRestrict hm)

theorem literalBookPeriodCubeSheetHomeomorph_apply (a : Qr) {r : ℝ}
    (hr : r < 1 / 4) (d : Dρ) (x : S a r d) :
    (literalBookPeriodCubeSheetHomeomorph normal bound rows q B idx hIdx hRow hActive hCover a hr d x : Qt) =
      ρ (x : Qr) := rfl

#print axioms literalBookPeriodization_add_actual_period
#print axioms literalBookPeriodCubeSheet_at_translated_center
#print axioms literalBookPeriodCubeSheet_isOpen
#print axioms literalBookPeriodCubeTarget_preimage
#print axioms literalBookPeriodCubeSheets_pairwise_disjoint
#print axioms literalBookPeriodCubeSheet_mapsTo
#print axioms literalBookPeriodCubeSheetHomeomorph_apply
end CannasHarness.Chapter29LiteralBookPeriodCubeSheets
