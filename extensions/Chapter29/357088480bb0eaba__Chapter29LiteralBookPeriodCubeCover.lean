import CannasHarness.Chapter29LiteralBookPeriodCubeSheets

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookPeriodCubeCover

open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookDiscretePeriodKernel
open CannasHarness.Chapter29LiteralBookAdditiveFaceOpenQuotient
open CannasHarness.Chapter29LiteralBookPeriodSmallCube
open CannasHarness.Chapter29LiteralBookPeriodCubeSheets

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

local notation "C" => literalBookPeriodSmallCube normal bound rows q B idx hIdx hRow hActive hCover
local notation "V" => literalBookPeriodCubeTarget normal bound rows q B idx hIdx hRow hActive hCover
local notation "S" => literalBookPeriodCubeSheet normal bound rows q B idx hIdx hRow hActive hCover

/-- The literal inverse branch with values in the unshifted cube. -/
def literalBookPeriodCubeHomeomorph (a : Qr) {r : ℝ} (hr : r < 1 / 4) :
    C a r ≃ₜ V a r := by
  have h : C a r = S a r (0 : Dρ) := by
    rw [literalBookPeriodCubeSheet_at_translated_center]
    change C a r = C (a + 0) r
    rw [add_zero]
  exact (Homeomorph.setCongr h).trans
    (literalBookPeriodCubeSheetHomeomorph normal bound rows q B idx hIdx hRow hActive hCover a hr 0)

local notation "E" => literalBookPeriodCubeHomeomorph normal bound rows q B idx hIdx hRow hActive hCover

theorem literalBookPeriodCubeHomeomorph_apply (a : Qr) {r : ℝ}
    (hr : r < 1 / 4) (x : C a r) :
    (E a hr x : Qt) = ρ (x : Qr) := rfl

/-- Every point over the actual cube target is uniquely the translate
of a point of the literal centered cube by an actual period. -/
def literalBookPeriodCubeTranslateHomeomorph (a : Qr) {r : ℝ} (hr : r < 1 / 4) :
    C a r × Dρ ≃ₜ ((ρ : Qr → Qt) ⁻¹' V a r) := by
  let g := fun p : C a r × Dρ => (p.1 : Qr) + (p.2 : Qr)
  have hm : ∀ p, g p ∈ (ρ : Qr → Qt) ⁻¹' V a r := by
    intro p
    change ρ ((p.1 : Qr) + (p.2 : Qr)) ∈ V a r
    rw [literalBookPeriodization_add_actual_period]
    exact ⟨(p.1 : Qr),p.1.property,rfl⟩
  let f := ((ρ : Qr → Qt) ⁻¹' V a r).codRestrict g hm
  have hf : Bijective f := by
    constructor
    · rintro ⟨u,d⟩ ⟨v,e⟩ h
      have h₁ : (u : Qr) + (d : Qr) = (v : Qr) + (e : Qr) := congrArg Subtype.val h
      have h₂ : ρ (u : Qr) = ρ (v : Qr) := by
        simpa only [literalBookPeriodization_add_actual_period] using congrArg (ρ : Qr → Qt) h₁
      have huv : u = v := Subtype.ext
        (literalBookPeriodSmallCube_injOn normal bound rows q B idx hIdx hRow hActive hCover a hr
          u.property v.property h₂)
      subst v
      have hde : d = e := Subtype.ext (add_left_cancel h₁)
      subst e
      rfl
    · rintro ⟨x,hx⟩
      rw [literalBookPeriodCubeTarget_preimage] at hx
      obtain ⟨d,hd⟩ := mem_iUnion.mp hx
      obtain ⟨u,hu,he⟩ := hd
      exact ⟨(⟨u,hu⟩,d),Subtype.ext he⟩
  have hc : Continuous g :=
    (continuous_subtype_val.comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd)
  have ho : IsOpenMap g := by
    intro s hs
    let g₁ (d : Dρ) := fun u : C a r => (u : Qr) + (d : Qr)
    let j₁ (d : Dρ) := fun u : C a r => (u,d)
    have h : g '' s = ⋃ d : Dρ, g₁ d '' (j₁ d ⁻¹' s) := by
      ext x
      constructor
      · rintro ⟨⟨u,d⟩,hp,rfl⟩
        exact mem_iUnion.mpr ⟨d,u,hp,rfl⟩
      · intro hx
        obtain ⟨d,u,hp,he⟩ := mem_iUnion.mp hx
        exact ⟨(u,d),hp,he⟩
    rw [h]
    apply isOpen_iUnion
    intro d
    have hg : IsOpenMap (g₁ d) :=
      (isOpenMap_add_right (d : Qr)).comp
        (literalBookPeriodSmallCube_isOpen normal bound rows q B idx hIdx hRow hActive hCover a r).isOpenMap_subtype_val
    exact hg _ (hs.preimage (continuous_id.prodMk continuous_const))
  exact (Equiv.ofBijective f hf).toHomeomorphOfContinuousOpen (hc.codRestrict hm) (ho.codRestrict hm)

local notation "T" => literalBookPeriodCubeTranslateHomeomorph normal bound rows q B idx hIdx hRow hActive hCover

/-- A real evenly covered neighborhood over the original additive face
quotient, with the original discrete period group as sheet index. -/
def literalBookPeriodCubeTrivialization (a : Qr) {r : ℝ} (hr : r < 1 / 4) :
    ((ρ : Qr → Qt) ⁻¹' V a r) ≃ₜ V a r × Dρ :=
  (T a hr).symm.trans (Homeomorph.prodCongr (E a hr) (Homeomorph.refl Dρ))

local notation "L" => literalBookPeriodCubeTrivialization normal bound rows q B idx hIdx hRow hActive hCover

theorem literalBookPeriodCubeTrivialization_symm_apply (a : Qr) {r : ℝ} (hr : r < 1 / 4)
    (y : V a r) (d : Dρ) :
    ((L a hr).symm (y,d) : Qr) = ((E a hr).symm y : Qr) + (d : Qr) := rfl

theorem literalBookPeriodCubeTrivialization_fst (a : Qr) {r : ℝ} (hr : r < 1 / 4)
    (x : (ρ : Qr → Qt) ⁻¹' V a r) :
    ((L a hr x).1 : Qt) = ρ (x : Qr) := by
  let e := L a hr
  have he := congrArg (fun z : ((ρ : Qr → Qt) ⁻¹' V a r) => ρ (z : Qr)) (e.symm_apply_apply x)
  change ρ ((e.symm ((e x).1,(e x).2)) : Qr) = ρ (x : Qr) at he
  rw [literalBookPeriodCubeTrivialization_symm_apply,literalBookPeriodization_add_actual_period,
    ← literalBookPeriodCubeHomeomorph_apply normal bound rows q B idx hIdx hRow hActive hCover a hr,
    Homeomorph.apply_symm_apply] at he
  exact he

/-- A concrete fixed-radius cube cover at every point of the same
target, with its product calibrated to the literal period map. -/
theorem literalBookRealFacePeriodization_evenly_covered (y : Qt) :
    ∃ a : Qr, ρ a = y ∧
      IsOpen (V a (1 / 8)) ∧ y ∈ V a (1 / 8) ∧
      DiscreteTopology Dρ ∧
      ∃ e : ((ρ : Qr → Qt) ⁻¹' V a (1 / 8)) ≃ₜ V a (1 / 8) × Dρ,
        ∀ x, ((e x).1 : Qt) = ρ (x : Qr) := by
  obtain ⟨a,rfl⟩ := (literalBookRealFacePeriodization_isOpenQuotientMap normal bound rows q).surjective y
  have hp : (0 : ℝ) < 1 / 8 := by norm_num
  have hs : (1 / 8 : ℝ) < 1 / 4 := by norm_num
  exact ⟨a,rfl,literalBookPeriodCubeTarget_isOpen normal bound rows q B idx hIdx hRow hActive hCover a (1 / 8),
    literalBookPeriodCubeTarget_center_mem normal bound rows q B idx hIdx hRow hActive hCover a hp,
    (literalBookAdditivePeriodKernel_closed_discrete normal bound rows q B idx hIdx hRow hActive hCover).2,
    L a hs,literalBookPeriodCubeTrivialization_fst normal bound rows q B idx hIdx hRow hActive hCover a hs⟩

#print axioms literalBookPeriodCubeHomeomorph_apply
#print axioms literalBookPeriodCubeTranslateHomeomorph
#print axioms literalBookPeriodCubeTrivialization_symm_apply
#print axioms literalBookPeriodCubeTrivialization_fst
#print axioms literalBookRealFacePeriodization_evenly_covered
end CannasHarness.Chapter29LiteralBookPeriodCubeCover
