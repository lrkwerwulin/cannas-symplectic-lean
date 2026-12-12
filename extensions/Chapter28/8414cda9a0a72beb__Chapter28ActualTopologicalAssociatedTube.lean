import CannasHarness.Chapter28ActualSliceNoExtraIntersections
import CannasHarness.Chapter28SectionSaturationOpenMap
import CannasHarness.Chapter28ActualAssociatedStabilizerAction
import Mathlib.Topology.Homeomorph.Quotient

/-! Actual topological G-times-normal-slice modulo FULL native H tube.
The quotient relation is PROVED to be precisely the actual stabilizer
relation, and the actual induced map is a homeomorphism onto an OPEN
G-invariant neighborhood. No smooth quotient atlas or symplectic orbit
normal form is claimed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Smooth
open CannasHarness.NativeInvariantNeighborhood
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitSliceProductInverse
open CannasHarness.Chapter28ActualNormalStabilizerAction
open CannasHarness.Chapter28ActualSliceNoExtraIntersections
open CannasHarness.Chapter28SectionSaturationOpenMap
open CannasHarness.Chapter28ActualAssociatedStabilizerAction
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,D)

/-- The topological associated tube with its actual original action map.
The relation is explicitly the actual H relation, not just an abstract
quotient witness. No H smooth structure or symplectic identity is stored. -/
structure ActualTopologicalAssociatedTube (ψ : SmoothAction D G E M) (p : M)
    {L N : Submodule ℝ E} (C : ActualStabilizerTransverseChart ψ p L N) where
  normalDomain : Set N
  normal_open : IsOpen normalDomain
  normal_zero : (0 : N) ∈ normalDomain
  normal_subset : normalDomain ⊆ {v : N | v.val ∈ C.chart.target}
  normal_invariant :
    letI : MulAction ↥(ψ.stabilizer p) N := normalAction ψ p C
    ∀ h : ↥(ψ.stabilizer p), ∀ v : N, h • v ∈ normalDomain ↔ v ∈ normalDomain
  associated_action : MulAction ↥(ψ.stabilizer p) (G × normalDomain)
  associated_action_continuous :
    letI : MulAction ↥(ψ.stabilizer p) (G × normalDomain) := associated_action
    Continuous (fun z : ↥(ψ.stabilizer p) × (G × normalDomain) ↦ z.1 • z.2)
  relation : Setoid (G × normalDomain)
  relation_is_actual_orbit :
    letI : MulAction ↥(ψ.stabilizer p) (G × normalDomain) := associated_action
    relation = MulAction.orbitRel ↥(ψ.stabilizer p) (G × normalDomain)
  relation_exact :
    letI : MulAction ↥(ψ.stabilizer p) N := normalAction ψ p C
    ∀ (g k : G) (v w : normalDomain), relation (g,v) (k,w) ↔
      ∃ h : ↥(ψ.stabilizer p), g = k*h.val ∧ w.val = h • v.val
  neighborhood : Set M
  neighborhood_open : IsOpen neighborhood
  center_mem : p ∈ neighborhood
  neighborhood_invariant : ∀ g : G, ∀ q ∈ neighborhood, ψ.action g q ∈ neighborhood
  identification : Quotient relation ≃ₜ neighborhood
  identification_actual : ∀ (g : G) (v : normalDomain),
    (identification (Quotient.mk relation (g,v))).val = ψ.action g (C.chart.symm v.val.val)
  identification_equivariant : ∀ (a g : G) (v : normalDomain),
    (identification (Quotient.mk relation (a*g,v))).val =
      ψ.action a (identification (Quotient.mk relation (g,v))).val

/-- From the ACTUALLY PROVED invariant transverse chart: genuine full
associated topological orbit tube, not merely basepoint fiber equality.
No local inverse, no-extra-intersections or tube homeomorphism is supplied. -/
theorem exists_actual_topological_associated_tube
    (ψ : SmoothAction D G E M) (p : M) {L N : Submodule ℝ E}
    (C : ActualStabilizerTransverseChart ψ p L N)
    (hL : L = (mfderiv J I (fun g : G ↦ ψ.action g p) 1).range) :
    Nonempty (ActualTopologicalAssociatedTube ψ p C) := by
  let H := ↥(ψ.stabilizer p)
  letI : MulAction H N := normalAction ψ p C
  letI : MulAction G M := ψ.toMulAction
  haveI : ContinuousSMul G M := ⟨ψ.smooth.continuous⟩
  have hCont : Continuous (fun z : H × N ↦ z.1 • z.2) := normalAction_continuous ψ p C
  obtain ⟨V,hVo,hV0,hVT,hVI,hFib⟩ := exists_actual_orbit_slice_fibers_mod_full_stabilizer ψ p C hL
  obtain ⟨Q⟩ := exists_actual_original_orbit_local_factorization ψ p
  obtain ⟨d,hd0,hdSub,hdEq,_,_⟩ := exists_actual_orbit_slice_product_inverse ψ p C Q hL
  obtain ⟨A,V0,hAo,hV0o,hAc,hV00,hBox⟩ := isOpen_prod_iff.mp d.open_source Q.center (0 : N) hd0
  let Z := invariantCore (G := H) (V ∩ V0)
  have hZo : IsOpen Z := isOpen_invariantCore hCont (hVo.inter hV0o)
  have hZ0 : (0 : N) ∈ Z := by
    intro h
    rw [normalAction_zero ψ p C]
    exact ⟨hV0,hV00⟩
  have hZSub : Z ⊆ V ∩ V0 := invariantCore_subset (V ∩ V0)
  have hZT : Z ⊆ {v : N | v.val ∈ C.chart.target} := fun _ hz ↦ hVT (hZSub hz).1
  have hZI (h : H) (v : N) : h • v ∈ Z ↔ v ∈ Z := smul_mem_invariantCore_iff (V ∩ V0) h v
  let σ : N → M := fun v ↦ C.chart.symm v.val
  let F : G × Z → M := fun z ↦ ψ.action z.1 (σ z.2.val)
  have hσ : Continuous (fun v : Z ↦ σ v.val) := (C.slice_smooth.mono hZT).continuousOn.restrict
  have hFC : Continuous F := ψ.smooth.continuous.comp (continuous_fst.prodMk (hσ.comp continuous_snd))
  have hsAt : ContinuousAt Q.sectionMap Q.center :=
    ((Q.section_smooth Q.center Q.parameters_center).contMDiffAt
      (Q.parameters_open.mem_nhds Q.parameters_center)).continuousAt
  have hFO : IsOpenMap F := isOpenMap_section_saturation Q.sectionMap σ Q.center hsAt Q.section_center Z hZo d
    (fun v hv ↦ hBox (show (Q.center,v) ∈ A ×ˢ V0 from ⟨hAc,(hZSub hv).2⟩)) hdEq
  let hAction : MulAction H (G × Z) := associatedAction ψ p C Z hZI
  letI : MulAction H (G × Z) := hAction
  let r : Setoid (G × Z) := MulAction.orbitRel H (G × Z)
  have hRel (x y : G × Z) : r x y ↔ F x = F y :=
    (associatedAction_orbit_relation ψ p C Z hZI x.1 y.1 x.2 y.2).trans
      (hFib x.1 y.1 x.2.val y.2.val (hZSub x.2.property).1 (hZSub y.2.property).1).symm
  let U : Set M := range F
  let qh : Quotient r ≃ₜ Quotient (Setoid.ker F) := Homeomorph.Quotient.congrRight hRel
  let e : Quotient r ≃ₜ U := qh.trans (Homeomorph.quotientKerEquivRange (hFO.isStrictMap hFC))
  have heActual (g : G) (v : Z) : (e (Quotient.mk r (g,v))).val = F (g,v) := rfl
  have hpU : p ∈ U := by
    refine ⟨(1,⟨0,hZ0⟩),?_⟩
    change ψ.action 1 (C.chart.symm 0) = p
    rw [ψ.one,C.inverse_center]
  have hUI (g : G) (q : M) (hq : q ∈ U) : ψ.action g q ∈ U := by
    obtain ⟨⟨k,v⟩,rfl⟩ := hq
    exact ⟨(g*k,v),ψ.mul g k (σ v.val)⟩
  refine ⟨{
    normalDomain := Z
    normal_open := hZo
    normal_zero := hZ0
    normal_subset := hZT
    normal_invariant := hZI
    associated_action := hAction
    associated_action_continuous := associatedAction_continuous ψ p C Z hZI
    relation := r
    relation_is_actual_orbit := rfl
    relation_exact := ?_
    neighborhood := U
    neighborhood_open := hFO.isOpen_range
    center_mem := hpU
    neighborhood_invariant := hUI
    identification := e
    identification_actual := heActual
    identification_equivariant := ?_ }⟩
  · intro g k v w
    exact associatedAction_orbit_relation ψ p C Z hZI g k v w
  · intro a g v
    rw [heActual,heActual]
    exact ψ.mul a g (σ v.val)

section RawHamiltonian
variable {D₀ E₀ G₀ : Type}
  [NormedAddCommGroup D₀] [NormedSpace ℝ D₀] [FiniteDimensional ℝ D₀]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [Group G₀] [TopologicalSpace G₀] [ChartedSpace D₀ G₀]
  [LieGroup 𝓘(ℝ,D₀) ∞ G₀] [IsTopologicalGroup G₀] [CompactSpace G₀] [IsMulCommutative G₀]
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace E₀ M₀] [IsManifold 𝓘(ℝ,E₀) ∞ M₀] [T2Space M₀]
local notation "I₀" => 𝓘(ℝ,E₀)

/-- RAW original finite-dimensional Hamiltonian pointwise identities:
construct the actual normal complement, actual invariant slice and full
native-H TOPLOGICAL associated tube. No slice, subgroup atlas, local
factorization/inverse, no-extra-intersections or tube witness is input. -/
theorem exists_raw_hamiltonian_topological_orbit_tube
    (ψ₀ : SmoothAction D₀ G₀ E₀ M₀) (p₀ : M₀)
    (omega : M₀ → LinearMap.BilinForm ℝ E₀)
    (ha : (omega p₀).IsAlt) (hn : (omega p₀).Nondegenerate)
    (homega : ∀ (g : G₀) (v w : E₀), omega (ψ₀.action g p₀)
      (mfderiv I₀ I₀ (ψ₀.action g) p₀ v) (mfderiv I₀ I₀ (ψ₀.action g) p₀ w) = omega p₀ v w)
    (Hμ : D₀ → M₀ → ℝ) (hdμ : ∀ a, MDifferentiableAt I₀ 𝓘(ℝ,ℝ) (Hμ a) p₀)
    (hinv : ∀ a (g : G₀), Hμ a (ψ₀.action g p₀) = Hμ a p₀)
    (hHam : ∀ (a : D₀) (v : E₀), omega p₀ (mfderiv 𝓘(ℝ,D₀) I₀ (fun g : G₀ ↦ ψ₀.action g p₀) 1 a) v =
      mfderiv I₀ 𝓘(ℝ,ℝ) (Hμ a) p₀ v) :
    let L := (mfderiv 𝓘(ℝ,D₀) I₀ (fun g : G₀ ↦ ψ₀.action g p₀) 1).range
    ∃ (N : Submodule ℝ E₀) (C : ActualStabilizerTransverseChart ψ₀ p₀ L N),
      Nonempty (ActualTopologicalAssociatedTube ψ₀ p₀ C) := by
  obtain ⟨W,T,_,_,_,_,_,_,⟨C⟩⟩ :=
    exists_actual_hamiltonian_stabilizer_transverse_slice ψ₀ p₀ omega ha hn homega Hμ hdμ hinv hHam
  exact ⟨W ⊔ T,C,exists_actual_topological_associated_tube ψ₀ p₀ C rfl⟩

end RawHamiltonian

end CannasHarness.Chapter28ActualTopologicalAssociatedTube
