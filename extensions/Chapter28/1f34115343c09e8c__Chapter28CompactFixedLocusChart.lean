import CannasHarness.Chapter28CompactFixedBochnerChart

/-! Arbitrary-dimensional fixed-stratum chart from the ACTUAL original
compact-group action. Both the native smooth chart and the true common
fixed tangent subspace are constructed. No fixed-locus manifold, local
representation, flattening or parametrization is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28CompactFixedLocusChart
open CannasHarness.Smooth
open CannasHarness.Chapter28CompactFixedTangentAverage
open CannasHarness.Chapter28CompactFixedBochnerChart

section Linear
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G]

/-- The true common fixed subspace of a continuous-linear representation. -/
def fixedLinearSpace (R : G →* (E ≃L[ℝ] E)) : Submodule ℝ E where
  carrier := {v | ∀ g : G, R g v = v}
  zero_mem' := fun g ↦ map_zero _
  add_mem' := fun hx hy g ↦ by rw [map_add,hx g,hy g]
  smul_mem' := fun c v hv g ↦ by rw [map_smul,hv g]

@[simp] theorem mem_fixedLinearSpace (R : G →* (E ≃L[ℝ] E)) (v : E) :
    v ∈ fixedLinearSpace R ↔ ∀ g : G, R g v = v := Iff.rfl

theorem fixedLinearSpace_closed (R : G →* (E ≃L[ℝ] E)) :
    IsClosed (fixedLinearSpace R : Set E) := by
  have he : (fixedLinearSpace R : Set E) = ⋂ g : G, {v | R g v = v} := by
    ext v
    change (∀ g : G, R g v = v) ↔ v ∈ ⋂ g : G, {v | R g v = v}
    simp only [mem_iInter,mem_setOf_eq]
  rw [he]
  exact isClosed_iInter fun g ↦ isClosed_eq (R g).continuous continuous_id

/-- Literal linear stabilizer, not merely the stabilizer Lie algebra. -/
def linearStabilizer (R : G →* (E ≃L[ℝ] E)) (v : E) : Subgroup G where
  carrier := {g | R g v = v}
  one_mem' := by
    change R 1 v = v
    rw [map_one]
    rfl
  mul_mem' := by
    intro g h hg hh
    change R (g*h) v = v
    rw [map_mul]
    change R g (R h v) = v
    rw [hh,hg]
  inv_mem' := by
    intro g hg
    change R g⁻¹ v = v
    have hh := congrArg (R g⁻¹) hg
    change R g⁻¹ (R g v) = R g⁻¹ v at hh
    change (R g⁻¹ * R g) v = R g⁻¹ v at hh
    rw [← map_mul,inv_mul_cancel,map_one] at hh
    exact hh.symm
end Linear

section Original
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "MI" => 𝓘(ℝ,E)
variable (ψ : SmoothAction D G E M) (p : M) (hp : ∀ g : G, ψ.action g p = p)

/-- An actual native C-infinity chart simultaneously identifies the FULL
stabilizer of every nearby original point with its literal derivative
representation stabilizer. The ORIGINAL group/model/atlas are retained;
there is no torus, symplectic, finite-dimensional or isolated-point input. -/
theorem exists_original_chart_exact_stabilizers :
    ∃ e : OpenPartialHomeomorph M E, p ∈ e.source ∧ e p = 0 ∧
      ContMDiffOn MI MI ∞ e e.source ∧ ContMDiffOn MI MI ∞ e.symm e.target ∧
      (∀ (g : G) (q : M), ψ.action g q ∈ e.source ↔ q ∈ e.source) ∧
      ∀ q ∈ e.source, ψ.stabilizer q =
        linearStabilizer (fixedTangentRepresentation ψ p hp) (e q) := by
  obtain ⟨e,hep,_hsub,he0,hF,hI,hSat,hEq,_hAvg,_hDer⟩ :=
    exists_original_smooth_equivariant_chart ψ p hp
  refine ⟨e,hep,he0,hF,hI,hSat,?_⟩
  intro q hq
  ext g
  change ψ.action g q = q ↔ fixedTangentRepresentation ψ p hp g (e q) = e q
  constructor
  · intro hg
    rw [← hEq g q hq,hg]
  · intro hg
    exact e.injOn ((hSat g q).mpr hq) hq ((hEq g q hq).trans hg)

/-- Construct a genuine native smooth parametrization of the ORIGINAL
fixed stratum from an OPEN neighborhood of zero in the ACTUAL common
fixed tangent subspace. The exact whole patch image and injectivity are
derived. No preexisting smooth structure on the fixed locus is assumed. -/
theorem exists_original_fixed_stratum_parametrization :
    ∃ e : OpenPartialHomeomorph M E, p ∈ e.source ∧ e p = 0 ∧
      ContMDiffOn MI MI ∞ e e.source ∧ ContMDiffOn MI MI ∞ e.symm e.target ∧
      let K := fixedLinearSpace (fixedTangentRepresentation ψ p hp)
      let V : Set K := (fun v : K ↦ (v : E)) ⁻¹' e.target
      let f : K → M := fun v ↦ e.symm (v : E)
      IsOpen V ∧ (0 : K) ∈ V ∧ f 0 = p ∧
      ContMDiffOn 𝓘(ℝ,K) MI ∞ f V ∧ InjOn f V ∧
      f '' V = e.source ∩ {q : M | ∀ g : G, ψ.action g q = q} := by
  obtain ⟨e,hep,_hsub,he0,hF,hI,hSat,hEq,_hAvg,_hDer⟩ :=
    exists_original_smooth_equivariant_chart ψ p hp
  let R := fixedTangentRepresentation ψ p hp
  let K := fixedLinearSpace R
  let V : Set K := (fun v : K ↦ (v : E)) ⁻¹' e.target
  let f : K → M := fun v ↦ e.symm (v : E)
  have hV : IsOpen V := e.open_target.preimage continuous_subtype_val
  have h0 : (0 : K) ∈ V := by
    change (0 : E) ∈ e.target
    rw [← he0]
    exact e.map_source hep
  have hf0 : f 0 = p := by
    change e.symm 0 = p
    rw [← he0]
    exact e.left_inv hep
  have hf : ContMDiffOn 𝓘(ℝ,K) MI ∞ f V :=
    hI.comp (K.subtypeL.contDiff.contMDiff.contMDiffOn) (fun _ hv ↦ hv)
  have hi : InjOn f V := by
    intro x hx y hy hxy
    apply Subtype.ext
    exact e.symm.injOn hx hy hxy
  refine ⟨e,hep,he0,hF,hI,hV,h0,hf0,hf,hi,?_⟩
  ext q
  constructor
  · rintro ⟨v,hv,rfl⟩
    have hq : e.symm (v : E) ∈ e.source := e.map_target hv
    refine ⟨hq,?_⟩
    intro g
    apply e.injOn ((hSat g _).mpr hq) hq
    rw [hEq g _ hq,e.right_inv hv]
    exact v.property g
  · rintro ⟨hq,hqFix⟩
    have hv : e q ∈ K := by
      intro g
      rw [← hEq g q hq,hqFix g]
    refine ⟨⟨e q,hv⟩,e.map_source hq,?_⟩
    exact e.left_inv hq

end Original
end CannasHarness.Chapter28CompactFixedLocusChart
