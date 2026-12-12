import CannasHarness.CodexAIGCWeinstein
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09ZeroDimensionalCounterexamples

abbrev Point := Fin 0→ℝ
local notation "I0" => 𝓘(ℝ,Point)
local notation "TP" => TangentBundle I0 Point
local instance tangent_subsingleton (p : Point) : Subsingleton (TangentSpace I0 p) := by
  change Subsingleton Point
  infer_instance

/-- Original zero-dimensional Euclidean manifold, a genuine singleton. -/
theorem point_subsingleton : Subsingleton Point:=inferInstance

theorem positive_tensor_zero (k : ℕ) (A : Point [⋀^Fin (k+1)]→L[ℝ]ℝ) : A=0 := by
  apply ContinuousAlternatingMap.ext
  intro vs
  exact A.toAlternatingMap.map_coord_zero 0 (Subsingleton.elim _ _)

local instance form_positive_subsingleton (k : ℕ) : Subsingleton (Form Point Point (k+1)) := by
  refine ⟨fun a b=>?_⟩
  funext p
  exact (positive_tensor_zero k (a p)).trans (positive_tensor_zero k (b p)).symm

/-- Actual H^1=0 is computed from native de Rham cocycles and quotient,
not supplied as a premise. All native one-forms on this model vanish. -/
theorem point_H1 : Subsingleton (DeRhamCohomology Point Point univ 1) := by
  infer_instance

/-- The actual zero form is genuinely smooth, closed and nondegenerate
on this zero-dimensional manifold, with the original native definitions. -/
def pointSymplectic : SymplecticForm Point Point where
  form:=0
  isSymplectic:=by
    refine ⟨?_,?_,?_⟩
    · intro p
      have hz : Form.inChart (0 : Form Point Point 2) p=(fun _ : Point=>(0 : Point [⋀^Fin 2]→L[ℝ]ℝ)):=by
        funext x
        exact positive_tensor_zero 1 _
      rw [hz]
      exact contDiffOn_const
    · intro p y _
      exact positive_tensor_zero 2 _
    · intro p u _
      exact Subsingleton.elim _ _

def pointIdentitySubmanifold : ClosedSubmanifold Point Point Point Point where
  inclusion:=id
  closedEmbedding:=by
    refine ⟨⟨contMDiff_id,?_⟩,Function.injective_id,?_⟩
    · intro p
      rw [mfderiv_id]
      exact fun _ _ _=>Subsingleton.elim _ _
    · intro K hK
      exact hK

theorem point_lagrangian : IsLagrangianSubmanifold pointSymplectic pointIdentitySubmanifold := by
  constructor
  · exact Subsingleton.elim _ _
  · simp [Module.finrank_zero_of_subsingleton]

local instance tangent_point_subsingleton : Subsingleton TP := by
  constructor
  rintro ⟨p,u⟩ ⟨q,v⟩
  have hp : p=q:=Subsingleton.elim _ _
  subst q
  congr 1
  exact Subsingleton.elim _ _

@[implicit_reducible]
def pointUniformity : UniformSpace Point:=⊥
@[implicit_reducible]
def tangentPointUniformity : UniformSpace TP:=⊥

theorem topology_unique_on_subsingleton {X : Type*} [Subsingleton X]
    (t₁ t₂ : TopologicalSpace X) : t₁=t₂ := by
  ext s
  by_cases hs:s=∅
  · simp [hs]
  · have hu : s=univ := by
      apply eq_univ_of_forall
      intro x
      obtain ⟨y,hy⟩:=Set.nonempty_iff_ne_empty.mpr hs
      have hxy : x=y:=Subsingleton.elim _ _
      exact hxy ▸ hy
    simp [hu]

theorem point_uniformity_compatible : pointUniformity.toTopologicalSpace=
    (inferInstance : TopologicalSpace Point):=topology_unique_on_subsingleton _ _

theorem tangent_uniformity_compatible : tangentPointUniformity.toTopologicalSpace=
    (inferInstance : TopologicalSpace TP):=topology_unique_on_subsingleton _ _

/-- The true identity lies in EVERY candidate C1 neighborhood, no matter
which compact tangent test set was chosen. -/
theorem identity_C1Near (V : Set (Point×Point)) (hV : V∈pointUniformity.uniformity)
    (K : Set TP) (W : Set (TP×TP)) (hW : W∈tangentPointUniformity.uniformity) :
    C1Near (E := Point) (F := Point) V K W id id := by
  constructor
  · intro p
    exact @refl_mem_uniformity Point pointUniformity p V hV
  · intro q _
    exact @refl_mem_uniformity TP tangentPointUniformity _ W hW

theorem identity_symplectic : IsSymplectomorphism pointSymplectic pointSymplectic
    (Diffeomorph.refl I0 Point ∞) := by
  exact Subsingleton.elim _ _

/-- A complete native counterexample to the UNRESTRICTED historical
9.6 signature, including actual compact point, symplectic form, compatible
uniformities, computed H1, and the true identity in every C1 neighborhood. -/
theorem historical_9_6_false : ¬nearbySymplectomorphismsFixedPointsStatement
    pointSymplectic pointUniformity tangentPointUniformity := by
  intro h
  obtain ⟨V,hV,K,_,W,hW,hh⟩:=h point_uniformity_compatible tangent_uniformity_compatible point_H1
  obtain ⟨x,y,hxy,_,_⟩:=hh (Diffeomorph.refl I0 Point ∞) identity_symplectic
    (identity_C1Near V hV K W hW)
  exact hxy (Subsingleton.elim _ _)

/-- Native counterexample to the UNRESTRICTED historical 9.7 signature.
This is kept separate from the book's possible strict submanifold
positive-codimension convention and any repaired positive-dimensional claim. -/
theorem historical_9_7_false : ¬nearbyLagrangianIntersectionsStatement
    pointIdentitySubmanifold pointSymplectic pointUniformity tangentPointUniformity := by
  intro h
  obtain ⟨V,hV,K,_,W,hW,hh⟩:=h point_uniformity_compatible tangent_uniformity_compatible point_H1 point_lagrangian
  obtain ⟨x,_,y,_,hxy⟩:=hh pointIdentitySubmanifold point_lagrangian (identity_C1Near V hV K W hW)
  exact hxy (Subsingleton.elim _ _)

#print axioms positive_tensor_zero
#print axioms point_H1
#print axioms pointSymplectic
#print axioms pointIdentitySubmanifold
#print axioms point_lagrangian
#print axioms identity_C1Near
#print axioms historical_9_6_false
#print axioms historical_9_7_false
end CannasHarness.Smooth.Ch09ZeroDimensionalCounterexamples
