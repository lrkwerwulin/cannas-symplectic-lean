import CannasHarness.Chapter29LiteralBookPeriodCubeCover

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section

open Set Function Topology
namespace RawChapter29LiteralBookPeriodSmallCube

open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookDiscretePeriodKernel
open CannasHarness.Chapter29LiteralBookPeriodSmallCube
open CannasHarness.Chapter29LiteralBookPeriodCubeSheets
open CannasHarness.Chapter29LiteralBookPeriodCubeCover

variable {K F : Type} [Fintype K]
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) →L[ℝ] ℝ)

local notation "W" => literalBookActiveRealSpace normal bound rows q
local notation "H" => literalBookActivePhaseSubgroup normal bound rows q
local notation "Qr" => ((K → ℝ) ⧸ W)
local notation "Qt" => ((K → AddCircle (1 : ℝ)) ⧸ H)
local notation "ρ" => literalBookRealFacePeriodization normal bound rows q
local notation "Dρ" => (ρ).ker

variable {U J : Type} [Fintype U] [Fintype J]
variable (B : Module.Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hi : ∀ i, idx i ∈ rows)
  (hr : ∀ i, B (Sum.inl i) = normal (idx i))
  (ha : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hc : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

local notation "EH" => literalBookRealQuotientComplementContinuousEquiv normal bound rows q B idx hi hr ha hc
local notation "C" => literalBookPeriodSmallCube normal bound rows q B idx hi hr ha hc
local notation "V" => literalBookPeriodCubeTarget normal bound rows q B idx hi hr ha hc
local notation "S" => literalBookPeriodCubeSheet normal bound rows q B idx hi hr ha hc

theorem raw_same_original_cover_exists_at_actual_additive_class (x : K → ℝ) :
    ∃ a : Qr, ρ a = QuotientAddGroup.mk' H (fun k => (x k : AddCircle (1 : ℝ))) ∧
      IsOpen (V a (1 / 8)) ∧
      QuotientAddGroup.mk' H (fun k => (x k : AddCircle (1 : ℝ))) ∈ V a (1 / 8) ∧
      DiscreteTopology Dρ ∧
      ∃ e : ((ρ : Qr → Qt) ⁻¹' V a (1 / 8)) ≃ₜ V a (1 / 8) × Dρ,
        ∀ u, ((e u).1 : Qt) = ρ (u : Qr) :=
  literalBookRealFacePeriodization_evenly_covered normal bound rows q B idx hi hr ha hc _

theorem raw_true_cube_uses_original_complement_intervals (a x : Qr) :
    x ∈ C a (1 / 8) ↔ ∀ j : J,
      EH a j - (1 / 8) < EH x j ∧ EH x j < EH a j + (1 / 8) :=
  literalBookPeriodSmallCube_coord_iff normal bound rows q B idx hi hr ha hc a x (1 / 8)

theorem raw_actual_cube_target_has_exact_open_disjoint_translates (a : Qr) :
    (ρ : Qr → Qt) ⁻¹' V a (1 / 8) = ⋃ d : Dρ, S a (1 / 8) d ∧
      Pairwise (fun d e : Dρ => Disjoint (S a (1 / 8) d) (S a (1 / 8) e)) ∧
      ∀ d : Dρ, IsOpen (S a (1 / 8) d) ∧
        ∃ h : S a (1 / 8) d ≃ₜ V a (1 / 8), ∀ x, (h x : Qt) = ρ (x : Qr) := by
  have hs : (1 / 8 : ℝ) < 1 / 4 := by norm_num
  refine ⟨literalBookPeriodCubeTarget_preimage normal bound rows q B idx hi hr ha hc a (1 / 8),
    literalBookPeriodCubeSheets_pairwise_disjoint normal bound rows q B idx hi hr ha hc a hs,?_⟩
  intro d
  exact ⟨literalBookPeriodCubeSheet_isOpen normal bound rows q B idx hi hr ha hc a (1 / 8) d,
    literalBookPeriodCubeSheetHomeomorph normal bound rows q B idx hi hr ha hc a hs d,
    literalBookPeriodCubeSheetHomeomorph_apply normal bound rows q B idx hi hr ha hc a hs d⟩

theorem raw_inverse_branches_translate_by_actual_kernel_element (a : Qr) (v : V a (1 / 8)) (d : Dρ) :
    ∃ e : ((ρ : Qr → Qt) ⁻¹' V a (1 / 8)) ≃ₜ V a (1 / 8) × Dρ,
      ∃ e₀ : C a (1 / 8) ≃ₜ V a (1 / 8),
        (e.symm (v,d) : Qr) = (e₀.symm v : Qr) + (d : Qr) ∧
        ρ (e.symm (v,d) : Qr) = (v : Qt) := by
  have hs : (1 / 8 : ℝ) < 1 / 4 := by norm_num
  let e := literalBookPeriodCubeTrivialization normal bound rows q B idx hi hr ha hc a hs
  refine ⟨e,literalBookPeriodCubeHomeomorph normal bound rows q B idx hi hr ha hc a hs,
    literalBookPeriodCubeTrivialization_symm_apply normal bound rows q B idx hi hr ha hc a hs v d,?_⟩
  rw [← literalBookPeriodCubeTrivialization_fst normal bound rows q B idx hi hr ha hc a hs]
  change ((e (e.symm (v,d))).1 : Qt) = (v : Qt)
  rw [e.apply_symm_apply]

/-- The unit grid translate is a genuine distinct sheet if the
original complement has a coordinate: all labels are not collapsed. -/
theorem raw_nonempty_complement_unit_grid_has_distinct_actual_sheet (a : Qr) (j : J) :
    ∃ d : Dρ, EH (d : Qr) j = 1 ∧ (a + (d : Qr)) ∈ S a (1 / 8) d ∧
      (a + (d : Qr)) ∉ C a (1 / 8) ∧ ρ (a + (d : Qr)) = ρ a := by
  have h : (fun _ : J => (1 : ℝ)) ∈ range (literalBookPeriodCast J : (J → ℤ) → (J → ℝ)) :=
    ⟨fun _ => (1 : ℤ),funext fun _ => Int.cast_one⟩
  rw [← literalBookAdditivePeriodKernel_actual_coordinate_image normal bound rows q B idx hi hr ha hc] at h
  obtain ⟨d,hd,hv⟩ := h
  let δ : Dρ := ⟨d,hd⟩
  have hj : EH (δ : Qr) j = 1 := congrFun hv j
  have hpos : (0 : ℝ) < 1 / 8 := by norm_num
  have hm := literalBookPeriodSmallCube_center_mem normal bound rows q B idx hi hr ha hc a hpos
  refine ⟨δ,hj,⟨a,hm,rfl⟩,?_,literalBookPeriodization_add_actual_period normal bound rows q a δ⟩
  intro he
  have h8 : |EH (a + (δ : Qr)) j - EH a j| < 1 / 8 := he j
  rw [map_add,Pi.add_apply,hj,add_comm,add_sub_cancel_right,abs_one] at h8
  norm_num at h8

#print axioms raw_same_original_cover_exists_at_actual_additive_class
#print axioms raw_true_cube_uses_original_complement_intervals
#print axioms raw_actual_cube_target_has_exact_open_disjoint_translates
#print axioms raw_inverse_branches_translate_by_actual_kernel_element
#print axioms raw_nonempty_complement_unit_grid_has_distinct_actual_sheet
end RawChapter29LiteralBookPeriodSmallCube
