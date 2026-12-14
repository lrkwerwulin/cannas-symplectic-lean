import CannasHarness.HW20ActualRowGaugeSlice
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Constructions.SumProd

/-! The actual HW20(1) row-pair exclusion of every unitary outside a
small identity window. The literal recoverable unitary matrix is
C Bᴴ, so the exclusion uses the original matrix topology, without
replaying compactness of U(k) or rebuilding any historical source. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 540000

noncomputable section
open Set Function Topology
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.HW20ActualRowOrbitWindow

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualUnitaryRows
open CannasHarness.Smooth.HW20ActualUnitaryOrbitJet

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "G" => (Matrix.unitaryGroup ι ℂ)
local notation "Z" => ActualRowZero ι κ
local notation "S" => Matrix ι ι ℂ
local notation "R" => Matrix ι κ ℂ
local notation "N" => ActualRowFixedModel ι ι
local notation "M" => ActualRowFixedModel ι κ

/-- Composition of actual row translations agrees with stock matrix
unitary multiplication. This is an interface to the historical action,
not a new assertion about orbit classes. -/
theorem actualRowMultiply_mul (u v : G) (A : Z) :
    actualUnitaryRowMultiply (u * v) A = actualUnitaryRowMultiply u (actualUnitaryRowMultiply v A) := by
  apply Subtype.ext
  exact Matrix.mul_assoc u.val v.val A.val

/-- If two actual row frames are related by u, their relative unitary
matrix is recovered from the pair itself, without choosing a lift. -/
theorem actualRowPair_matrix (B C : Z) (u : G) (h : actualUnitaryRowMultiply u B = C) :
    C.val * B.valᴴ = u.val := by
  rw [← h,actualUnitaryRowMultiply_val,Matrix.mul_assoc,B.property,Matrix.mul_one]

/-- The entire complement of a prescribed identity window is excluded
on a common actual open neighborhood of the two row representatives. -/
theorem actualRowPair_smallUnitary (A : Z) (U : Set G) (hU : IsOpen U) (h1 : (1 : G) ∈ U) :
    ∃ V : Set Z, IsOpen V ∧ A ∈ V ∧
      ∀ B ∈ V, ∀ C ∈ V, ∀ u : G, actualUnitaryRowMultiply u B = C → u ∈ U := by
  obtain ⟨W,hW,hWU⟩ : ∃ W : Set S, IsOpen W ∧ (Subtype.val : G → S) ⁻¹' W = U :=
    isOpen_induced_iff.mp hU
  let f : Z × Z → S := fun p ↦ p.2.val * p.1.valᴴ
  have h₁ : Continuous (fun p : Z × Z ↦ p.1.val) := continuous_subtype_val.comp continuous_fst
  have h₂ : Continuous (fun p : Z × Z ↦ p.2.val) := continuous_subtype_val.comp continuous_snd
  have hf : Continuous f := h₂.matrix_mul h₁.matrix_conjTranspose
  have hA : (A,A) ∈ f ⁻¹' W := by
    rw [← hWU] at h1
    change A.val * A.valᴴ ∈ W
    rw [A.property]
    exact h1
  obtain ⟨V₁,V₂,hV₁,hV₂,hA₁,hA₂,hV⟩ := isOpen_prod_iff.mp (hW.preimage hf) A A hA
  refine ⟨V₁ ∩ V₂,hV₁.inter hV₂,⟨hA₁,hA₂⟩,?_⟩
  intro B hB C hC u h
  have hBC : (B,C) ∈ f ⁻¹' W := hV ⟨hB.1,hC.2⟩
  change C.val * B.valᴴ ∈ W at hBC
  rw [actualRowPair_matrix B C u h] at hBC
  rw [← hWU]
  exact hBC

local instance unitaryCharted : ChartedSpace N G := actualUnitaryGramChartedSpace ι
local instance rowCharted : ChartedSpace M Z := actualRowLevelChartedSpace ι κ

/-- Honest row translation with explicit inverse given by the inverse
stock unitary element. -/
def actualRowTranslate (u : G) : Z ≃ₜ Z where
  toFun := actualUnitaryRowMultiply u
  invFun := actualUnitaryRowMultiply u⁻¹
  left_inv A := by
    rw [← actualRowMultiply_mul,inv_mul_cancel,actualUnitaryOrbit_one]
  right_inv A := by
    rw [← actualRowMultiply_mul,mul_inv_cancel,actualUnitaryOrbit_one]
  continuous_toFun := by
    have h : ContMDiff 𝓘(ℝ,M) (ModelWithCorners.prod 𝓘(ℝ,N) 𝓘(ℝ,M)) ∞
        (fun B : Z ↦ (u,B)) := contMDiff_const.prodMk contMDiff_id
    exact (actualUnitaryRowMultiply_smooth.comp h).continuous
  continuous_invFun := by
    have h : ContMDiff 𝓘(ℝ,M) (ModelWithCorners.prod 𝓘(ℝ,N) 𝓘(ℝ,M)) ∞
        (fun B : Z ↦ (u⁻¹,B)) := contMDiff_const.prodMk contMDiff_id
    exact (actualUnitaryRowMultiply_smooth.comp h).continuous

theorem actualRowTranslate_apply (u : G) (A : Z) :
    actualRowTranslate u A = actualUnitaryRowMultiply u A := rfl


theorem actualRowTranslate_smooth (u : G) :
    ContMDiff 𝓘(ℝ,M) 𝓘(ℝ,M) ∞ (actualRowTranslate u : Z → Z) := by
  have h : ContMDiff 𝓘(ℝ,M) (ModelWithCorners.prod 𝓘(ℝ,N) 𝓘(ℝ,M)) ∞
      (fun B : Z ↦ (u,B)) := contMDiff_const.prodMk contMDiff_id
  exact actualUnitaryRowMultiply_smooth.comp h

theorem actualRowTranslate_inverse_smooth (u : G) :
    ContMDiff 𝓘(ℝ,M) 𝓘(ℝ,M) ∞ ((actualRowTranslate u).symm : Z → Z) :=
  actualRowTranslate_smooth u⁻¹

/-- Saturation by all actual unitary translates, on the original row
space and its inherited matrix topology. -/
def actualRowSaturate (V : Set Z) : Set Z :=
  ⋃ u : G, actualRowTranslate u '' V

theorem actualRowSaturate_mem_iff (V : Set Z) (B : Z) :
    B ∈ actualRowSaturate V ↔ ∃ u : G, ∃ C ∈ V, actualUnitaryRowMultiply u C = B := by
  simp only [actualRowSaturate,mem_iUnion,mem_image,actualRowTranslate_apply]

theorem actualRowSaturate_open {V : Set Z} (hV : IsOpen V) : IsOpen (actualRowSaturate V) :=
  isOpen_iUnion fun u ↦ (actualRowTranslate u).isOpenMap V hV

theorem actualRowSaturate_forward {V : Set Z} {B : Z} (hB : B ∈ actualRowSaturate V) (g : G) :
    actualUnitaryRowMultiply g B ∈ actualRowSaturate V := by
  obtain ⟨u,C,hC,rfl⟩ := (actualRowSaturate_mem_iff V B).mp hB
  exact (actualRowSaturate_mem_iff _ _).mpr ⟨g * u,C,hC,actualRowMultiply_mul g u C⟩

#print axioms actualRowPair_matrix
#print axioms actualRowPair_smallUnitary
#print axioms actualRowTranslate_apply
#print axioms actualRowSaturate_open
#print axioms actualRowSaturate_forward
end CannasHarness.Smooth.HW20ActualRowOrbitWindow
