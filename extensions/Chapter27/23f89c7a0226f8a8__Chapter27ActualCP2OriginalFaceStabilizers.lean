import CannasHarness.Chapter27ActualCPBookRayStabilizer
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Cannas §27.3, original example 2. Read the true torus stabilizer
over each relative open edge and the interior of the actual moment
triangle, without including the fixed vertices in the open edges. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped BigOperators Manifold ContDiff
namespace CannasHarness.Smooth.Ch27CPBookPolytope
open Ch21HW16 Ch26HW20Hopf Ch26HW20NativeCP
open scoped CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch25HW19Weights
open scoped CannasHarness.Smooth.Ch26HW20NativeCP
open CannasHarness.Chapter29StandardCircleProductManifold

local notation "P" => HW20NativeCP 2
local notation "T" => (Fin 2 → Circle)
local notation "V" => (Fin 2 → ℝ)
local notation "W" => cpBookMomentWeights 2

theorem cp2BookWeight_zero (x : V) : W x 0 = 1 + 2 * (x 0 + x 1) := by
  rw [cpBookMomentWeights,Fin.cons_zero,Fin.sum_univ_two]
theorem cp2BookWeight_one (x : V) : W x 1 = -2 * x 0 := rfl
theorem cp2BookWeight_two (x : V) : W x 2 = -2 * x 1 := rfl

def cp2BookOpenInterior (x : V) : Prop := ∀ i : Fin 3, 0 < W x i
def cp2BookOpenEdge (x : V) (k : Fin 3) : Prop :=
  W x k = 0 ∧ ∀ i : Fin 3, i ≠ k → 0 < W x i

theorem cp2BookOpenInterior_iff (x : V) :
    cp2BookOpenInterior x ↔ x 0 < 0 ∧ x 1 < 0 ∧ -(1/2 : ℝ) < x 0 + x 1 := by
  constructor
  · intro hx
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    rw [cp2BookWeight_zero] at h0
    rw [cp2BookWeight_one] at h1
    rw [cp2BookWeight_two] at h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨a,b,c⟩ i
    fin_cases i
    · change 0 < W x 0
      rw [cp2BookWeight_zero]
      linarith
    · change 0 < W x 1
      rw [cp2BookWeight_one]
      linarith
    · change 0 < W x 2
      rw [cp2BookWeight_two]
      linarith

theorem cp2BookOpenEdge_zero_iff (x : V) :
    cp2BookOpenEdge x 0 ↔ x 0 + x 1 = -(1/2 : ℝ) ∧ x 0 < 0 ∧ x 1 < 0 := by
  constructor
  · rintro ⟨h0,h⟩
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    rw [cp2BookWeight_zero] at h0
    rw [cp2BookWeight_one] at h1
    rw [cp2BookWeight_two] at h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨a,b,c⟩
    refine ⟨?_,?_⟩
    · rw [cp2BookWeight_zero]
      linarith
    · intro i hi
      fin_cases i
      · exact False.elim (hi rfl)
      · change 0 < W x 1
        rw [cp2BookWeight_one]
        linarith
      · change 0 < W x 2
        rw [cp2BookWeight_two]
        linarith

theorem cp2BookOpenEdge_one_iff (x : V) :
    cp2BookOpenEdge x 1 ↔ x 0 = 0 ∧ -(1/2 : ℝ) < x 1 ∧ x 1 < 0 := by
  constructor
  · rintro ⟨h1,h⟩
    have h0 := h 0 (by decide)
    have h2 := h 2 (by decide)
    rw [cp2BookWeight_zero] at h0
    rw [cp2BookWeight_one] at h1
    rw [cp2BookWeight_two] at h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨a,b,c⟩
    refine ⟨?_,?_⟩
    · rw [cp2BookWeight_one]
      linarith
    · intro i hi
      fin_cases i
      · change 0 < W x 0
        rw [cp2BookWeight_zero]
        linarith
      · exact False.elim (hi rfl)
      · change 0 < W x 2
        rw [cp2BookWeight_two]
        linarith

theorem cp2BookOpenEdge_two_iff (x : V) :
    cp2BookOpenEdge x 2 ↔ x 1 = 0 ∧ -(1/2 : ℝ) < x 0 ∧ x 0 < 0 := by
  constructor
  · rintro ⟨h2,h⟩
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    rw [cp2BookWeight_zero] at h0
    rw [cp2BookWeight_one] at h1
    rw [cp2BookWeight_two] at h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨a,b,c⟩
    refine ⟨?_,?_⟩
    · rw [cp2BookWeight_two]
      linarith
    · intro i hi
      fin_cases i
      · change 0 < W x 0
        rw [cp2BookWeight_zero]
        linarith
      · change 0 < W x 1
        rw [cp2BookWeight_one]
        linarith
      · exact False.elim (hi rfl)

theorem cp2BookInterior_stabilizer (p : P)
    (hp : cp2BookOpenInterior (cpBookMomentCoordinates 2 p)) :
    cpBookPhaseStabilizer 2 p = ⊥ := by
  ext g
  change g ∈ cpBookPhaseStabilizer 2 p ↔ g = 1
  constructor
  · intro h
    have hg := (cpBookPhaseStabilizer_mem_iff_momentWeights 2 p g).mp h
    funext i
    change g i = 1
    have he := hg i.succ 0 (hp i.succ) (hp 0)
    simpa only [cpBookPhaseEmbedding_succ,cpBookPhaseEmbedding_zero] using he
  · rintro rfl
    exact (cpBookPhaseStabilizer 2 p).one_mem

/-- On the face with missing coordinate k, the primitive stabilizer
is the diagonal circle for k=0, the first circle for k=1, and the
second circle for k=2. -/
def cp2BookEdgeCircle (k : Fin 3) : Circle →* T where
  toFun a i := if k = 0 then a else if i.succ = k then a else 1
  map_one' := by
    funext i
    by_cases hk : k = 0 <;> simp [hk]
  map_mul' a b := by
    funext i
    by_cases hk : k = 0
    · simp [hk]
    · by_cases hi : i.succ = k <;> simp [hk,hi]

theorem cp2BookEdgeCircle_eval (k : Fin 3) (a : Circle) (i : Fin 2) :
    cp2BookEdgeCircle k a i = (if k = 0 then a else if i.succ = k then a else 1) := rfl

theorem cp2BookEdgeCircle_injective (k : Fin 3) : Injective (cp2BookEdgeCircle k) := by
  intro a b h
  fin_cases k
  · exact congrFun h (0:Fin 2)
  · exact congrFun h (0:Fin 2)
  · exact congrFun h (1:Fin 2)

theorem cp2BookEdgeCircle_smooth (k : Fin 3) :
    ContMDiff (𝓡 1) 𝓘(ℝ,CircleProductModel (Fin 2)) ∞ (cp2BookEdgeCircle k) := by
  apply standardCircleProduct_contMDiff_of_coords (Fin 2) _ _
  intro i
  simp only [cp2BookEdgeCircle_eval]
  have hId : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun a : Circle => a) := by
    change ContMDiff (𝓡 1) (𝓡 1) ∞ (id : Circle → Circle)
    exact contMDiff_id
  by_cases hk : k = 0
  · simpa only [if_pos hk] using hId
  · by_cases hi : i.succ = k
    · simpa only [if_neg hk,if_pos hi] using hId
    · simpa only [if_neg hk,if_neg hi] using (contMDiff_const :
        ContMDiff (𝓡 1) (𝓡 1) ∞ (fun _ : Circle => (1:Circle)))

private theorem cp2BookEdgeCircle_phase_agrees (k : Fin 3) (a : Circle) (i : Fin 3) (h : i ≠ k) :
    cpBookPhaseEmbedding 2 (cp2BookEdgeCircle k a) i = if k = 0 then a else 1 := by
  refine Fin.cases ?_ (fun j => ?_) i h
  · intro h0
    rw [cpBookPhaseEmbedding_zero,if_neg h0.symm]
  · intro hj
    rw [cpBookPhaseEmbedding_succ,cp2BookEdgeCircle_eval,if_neg hj]

/-- The unique active pair of homogeneous coordinates decides every
edge stabilizer element. -/
theorem cp2BookEdgeStabilizer_iff_active (p : P) (k : Fin 3)
    (hp : cp2BookOpenEdge (cpBookMomentCoordinates 2 p) k) (g : T) :
    g ∈ cpBookPhaseStabilizer 2 p ↔ ∀ (i j : Fin 3), i ≠ k → j ≠ k →
      cpBookPhaseEmbedding 2 g i = cpBookPhaseEmbedding 2 g j := by
  rw [cpBookPhaseStabilizer_mem_iff_momentWeights]
  constructor
  · intro he i j hi hj
    exact he i j (hp.2 i hi) (hp.2 j hj)
  · intro he i j hi hj
    have hi' : i ≠ k := by
      intro h
      subst i
      rw [hp.1] at hi
      exact (lt_irrefl _ hi)
    have hj' : j ≠ k := by
      intro h
      subst j
      rw [hp.1] at hj
      exact (lt_irrefl _ hj)
    exact he i j hi' hj'

theorem cp2BookEdge_stabilizer_range (p : P) (k : Fin 3)
    (hp : cp2BookOpenEdge (cpBookMomentCoordinates 2 p) k) :
    (cpBookPhaseStabilizer 2 p : Set T) = Set.range (cp2BookEdgeCircle k) := by
  ext g
  change g ∈ cpBookPhaseStabilizer 2 p ↔ g ∈ Set.range (cp2BookEdgeCircle k)
  rw [cp2BookEdgeStabilizer_iff_active p k hp g]
  constructor
  · intro h
    fin_cases k
    · have he := h (0:Fin 2).succ (1:Fin 2).succ (by decide) (by decide)
      rw [cpBookPhaseEmbedding_succ,cpBookPhaseEmbedding_succ] at he
      refine ⟨g 0,?_⟩
      funext i
      fin_cases i
      · rfl
      · exact he
    · have he := h (1:Fin 2).succ 0 (by decide) (by decide)
      rw [cpBookPhaseEmbedding_succ,cpBookPhaseEmbedding_zero] at he
      refine ⟨g 0,?_⟩
      funext i
      fin_cases i
      · rfl
      · exact he.symm
    · have he := h (0:Fin 2).succ 0 (by decide) (by decide)
      rw [cpBookPhaseEmbedding_succ,cpBookPhaseEmbedding_zero] at he
      refine ⟨g 1,?_⟩
      funext i
      fin_cases i
      · exact he.symm
      · rfl
  · rintro ⟨a,rfl⟩ i j hi hj
    exact (cp2BookEdgeCircle_phase_agrees k a i hi).trans
      (cp2BookEdgeCircle_phase_agrees k a j hj).symm

theorem cp2BookEdge_stabilizer_circle (p : P) (k : Fin 3)
    (hp : cp2BookOpenEdge (cpBookMomentCoordinates 2 p) k) :
    Nonempty (Circle ≃ₜ cpBookPhaseStabilizer 2 p) := by
  have hR := cp2BookEdge_stabilizer_range p k hp
  have hM (a : Circle) : cp2BookEdgeCircle k a ∈ cpBookPhaseStabilizer 2 p := by
    change cp2BookEdgeCircle k a ∈ (cpBookPhaseStabilizer 2 p : Set T)
    rw [hR]
    exact mem_range_self a
  let f (a : Circle) : cpBookPhaseStabilizer 2 p := ⟨cp2BookEdgeCircle k a,hM a⟩
  have hf : Continuous f := (cp2BookEdgeCircle_smooth k).continuous.subtype_mk hM
  have hs : Surjective f := by
    intro g
    have hg : g.val ∈ Set.range (cp2BookEdgeCircle k) := by
      rw [←hR]
      exact g.property
    obtain ⟨a,ha⟩ := hg
    exact ⟨a,Subtype.ext ha⟩
  have hi : Injective f := fun _ _ h => cp2BookEdgeCircle_injective k (congrArg Subtype.val h)
  let e := Equiv.ofBijective f ⟨hi,hs⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) hf⟩

theorem cp2BookMoment_triangle :
    Set.range (cpBookMomentCoordinates 2) =
      {x : V | x 0 ≤ 0 ∧ x 1 ≤ 0 ∧ -(1/2 : ℝ) ≤ x 0 + x 1} := by
  rw [cpBookMomentImage]
  ext x
  constructor
  · intro hx
    refine ⟨hx.1 0,hx.1 1,?_⟩
    simpa only [Fin.sum_univ_two] using hx.2
  · rintro ⟨h0,h1,h⟩
    refine ⟨?_,?_⟩
    · intro i
      fin_cases i <;> assumption
    · simpa only [Fin.sum_univ_two] using h

/-- The strict inequalities are the actual topological interior of the
original moment triangle in the full original two-coordinate target. -/
theorem cp2BookMomentTriangle_interior :
    interior (Set.range (cpBookMomentCoordinates 2)) = {x : V | cp2BookOpenInterior x} := by
  let a : V →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let b : V →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let c : V →L[ℝ] ℝ := a + b
  have hOa : IsOpenMap a := isOpenMap_eval 0
  have hOb : IsOpenMap b := isOpenMap_eval 1
  have hSc : Surjective c := by
    intro r
    exact ⟨![r,0],add_zero r⟩
  have hOc : IsOpenMap c := LinearMap.isOpenMap_of_finiteDimensional c.toLinearMap hSc
  have hA := hOa.preimage_interior_eq_interior_preimage a.continuous (Iic (0:ℝ))
  have hB := hOb.preimage_interior_eq_interior_preimage b.continuous (Iic (0:ℝ))
  have hC := hOc.preimage_interior_eq_interior_preimage c.continuous (Ici (-(1/2 : ℝ)))
  have hTriangle : Set.range (cpBookMomentCoordinates 2) =
      (a ⁻¹' Iic (0:ℝ)) ∩ ((b ⁻¹' Iic (0:ℝ)) ∩ (c ⁻¹' Ici (-(1/2 : ℝ)))) := cp2BookMoment_triangle
  rw [hTriangle,interior_inter,interior_inter,←hA,←hB,←hC]
  simp only [interior_Iic,interior_Ici]
  ext x
  change (x 0 < 0 ∧ x 1 < 0 ∧ -(1/2 : ℝ) < x 0 + x 1) ↔ cp2BookOpenInterior x
  exact (cp2BookOpenInterior_iff x).symm

theorem cp2BookActualInterior_fixes_iff_one (p : P)
    (hp : cpBookMomentCoordinates 2 p ∈ interior (Set.range (cpBookMomentCoordinates 2)))
    (g : T) :
    (cpBookPhaseAction 2).action g p = p ↔ g = 1 := by
  rw [cp2BookMomentTriangle_interior] at hp
  change g ∈ cpBookPhaseStabilizer 2 p ↔ g = 1
  rw [cp2BookInterior_stabilizer p hp]
  exact Subgroup.mem_bot

#print axioms cp2BookOpenInterior_iff
#print axioms cp2BookOpenEdge_zero_iff
#print axioms cp2BookOpenEdge_one_iff
#print axioms cp2BookOpenEdge_two_iff
#print axioms cp2BookInterior_stabilizer
#print axioms cp2BookEdge_stabilizer_range
#print axioms cp2BookEdge_stabilizer_circle
#print axioms cp2BookMoment_triangle
#print axioms cp2BookMomentTriangle_interior
#print axioms cp2BookActualInterior_fixes_iff_one
end CannasHarness.Smooth.Ch27CPBookPolytope
