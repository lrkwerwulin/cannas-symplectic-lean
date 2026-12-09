import CannasHarness.CodexAIGCChapter26CELowSquare

/-! §26.2 PDF173:b005,b009: genuine H¹ and H² from the verified
low-degree native Chevalley differentials, with the printed descriptions. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch26CEH1

variable {D G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "br" => lieBracketAtUnit (G := G)

abbrev NativeCEOneCocycles := LinearMap.ker (nativeCEOne (D := D) G)
abbrev NativeCETwoCocycles := LinearMap.ker (nativeCETwo (D := D) G)
abbrev NativeCEOneBoundaries (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] :=
  LinearMap.range (nativeCEZero (D := D))
abbrev NativeCETwoBoundaries := LinearMap.range (nativeCEOne (D := D) G)

/-- Degree one, using only the actual maps in degrees zero and one. -/
abbrev NativeCEH1 :=
  cohomologyQuotient (NativeCEOneCocycles (D := D) (G := G)) (NativeCEOneBoundaries D)

/-- Degree two, using only the actual maps in degrees one and two. -/
abbrev NativeCEH2 :=
  cohomologyQuotient (NativeCETwoCocycles (D := D) (G := G)) (NativeCETwoBoundaries (D := D) (G := G))

theorem nativeCEOne_boundaries_le_cocycles :
    NativeCEOneBoundaries D ≤ NativeCEOneCocycles (D := D) (G := G) :=
  LinearMap.range_le_ker_iff.mpr (nativeCEOne_comp_zero (D := D) (G := G))

theorem nativeCETwo_boundaries_le_cocycles [FiniteDimensional ℝ D] :
    NativeCETwoBoundaries (D := D) (G := G) ≤ NativeCETwoCocycles (D := D) (G := G) :=
  LinearMap.range_le_ker_iff.mpr (nativeCETwo_comp_one (D := D) (G := G))

theorem nativeCEOne_cocycle_iff (c : D →L[ℝ] ℝ) :
    covectorEquiv c ∈ NativeCEOneCocycles (D := D) (G := G) ↔
      c ∈ ch26CommutatorAnnihilator (D := D) (G := G) := by
  constructor
  · intro hc X Y
    have h : nativeCEOne G (covectorEquiv c) = 0 := hc
    have hv := congrArg (fun a : Ch26ChevalleyCochain D 2 => a ![X,Y]) h
    simpa [nativeCEOne_apply] using hv
  · intro hc
    change nativeCEOne G (covectorEquiv c) = 0
    apply ContinuousAlternatingMap.ext
    intro v
    rw [nativeCEOne_apply, hc (v 0) (v 1)]
    simp

/-- The textbook H¹ identification, for the genuine low-degree quotient and
without assuming a full Chevalley realization. -/
def nativeCEH1Equiv :
    NativeCEH1 (D := D) (G := G) ≃ₗ[ℝ] ch26CommutatorAnnihilator (D := D) (G := G) := by
  have hb : (NativeCEOneBoundaries D).comap (NativeCEOneCocycles (D := D) (G := G)).subtype = ⊥ := by
    change (LinearMap.range (nativeCEZero (D := D))).comap _ = ⊥
    rw [nativeCEZero,LinearMap.range_zero,Submodule.comap_bot]
    exact Submodule.ker_subtype (NativeCEOneCocycles (D := D) (G := G))
  let K := NativeCEOneCocycles (D := D) (G := G)
  let N : Submodule ℝ K := (NativeCEOneBoundaries D).comap K.subtype
  have hb' : N = ⊥ := hb
  let e := Submodule.quotEquivOfEqBot (R := ℝ) (M := ↥K) N hb'
  let L : K ≃ₗ[ℝ] ch26CommutatorAnnihilator (D := D) (G := G) :=
    { toFun := fun a => ⟨covectorEquiv.symm a.1, (nativeCEOne_cocycle_iff (G := G) _).mp
        (by rw [covectorEquiv.apply_symm_apply]; exact a.2)⟩
      invFun := fun c => ⟨covectorEquiv c.1, (nativeCEOne_cocycle_iff (G := G) _).mpr c.2⟩
      left_inv := fun a => Subtype.ext (covectorEquiv.apply_symm_apply a.1)
      right_inv := fun c => Subtype.ext (covectorEquiv.symm_apply_apply c.1)
      map_add' := fun a b => Subtype.ext (covectorEquiv.symm.map_add a.1 b.1)
      map_smul' := fun r a => Subtype.ext (covectorEquiv.symm.map_smul r a.1) }
  exact e.trans L

theorem nativeCETwo_cocycle_iff (a : Ch26ChevalleyCochain D 2) :
    a ∈ NativeCETwoCocycles (D := D) (G := G) ↔
      ∀ x y z : D, -a ![br x y,z] + a ![br x z,y] - a ![br y z,x] = 0 := by
  constructor
  · intro h x y z
    have he : nativeCETwo G a = 0 := h
    have hp := congrArg (fun b : Ch26ChevalleyCochain D 3 => b ![x,y,z]) he
    simpa [nativeCETwo_apply] using hp
  · intro h
    change nativeCETwo G a = 0
    apply ContinuousAlternatingMap.ext
    intro v
    rw [nativeCETwo_apply]
    exact h (v 0) (v 1) (v 2)

theorem nativeCETwo_boundary_iff (a : Ch26ChevalleyCochain D 2) :
    a ∈ NativeCETwoBoundaries (D := D) (G := G) ↔
      ∃ c : D →L[ℝ] ℝ, ∀ x y : D, a ![x,y] = -c (br x y) := by
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨c,rfl⟩ := covectorEquiv.surjective b
    exact ⟨c,fun x y => nativeCEOne_apply (G := G) c ![x,y]⟩
  · rintro ⟨c,h⟩
    refine ⟨covectorEquiv c, ?_⟩
    apply ContinuousAlternatingMap.ext
    intro v
    rw [nativeCEOne_apply]
    have hv : v = ![v 0,v 1] := by ext i; fin_cases i <;> rfl
    exact (h (v 0) (v 1)).symm.trans (congrArg a hv).symm

/-- The genuine degree-two class of a genuine two-cocycle. -/
def nativeCEH2Class (a : NativeCETwoCocycles (D := D) (G := G)) : NativeCEH2 (D := D) (G := G) :=
  Quotient.mk _ a

/-- A degree-two class vanishes exactly when its representative is the
negative evaluation of a covector on brackets. -/
theorem nativeCEH2Class_eq_zero_iff (a : NativeCETwoCocycles (D := D) (G := G)) :
    nativeCEH2Class a = 0 ↔ ∃ c : D →L[ℝ] ℝ, ∀ x y : D, a.1 ![x,y] = -c (br x y) := by
  have h : nativeCEH2Class a = 0 ↔ a.1 ∈ NativeCETwoBoundaries (D := D) (G := G) :=
    Submodule.Quotient.mk_eq_zero _
  exact h.trans (nativeCETwo_boundary_iff (G := G) a.1)

#print axioms nativeCEOne_boundaries_le_cocycles
#print axioms nativeCETwo_boundaries_le_cocycles
#print axioms nativeCEH1Equiv
#print axioms nativeCETwo_cocycle_iff
#print axioms nativeCEH2Class_eq_zero_iff
end CannasHarness.Smooth.Ch26CEH1
