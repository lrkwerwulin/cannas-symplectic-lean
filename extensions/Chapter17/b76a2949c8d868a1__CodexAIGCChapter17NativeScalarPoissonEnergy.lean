import CannasHarness.CodexAIGCChapter17NativeDeRhamOneFinite
import CannasHarness.CodexAIGCUnnumbered17CanonicalHodgePairing
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! The actual scalar Dirichlet energy completion on a compact smooth oriented
real four-manifold. The codifferential source annihilates locally constant
tests. Projection onto the closed exact-gradient subspace solves the Poisson
equation variationally; no smooth representability or regularity is asserted. -/
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter Module MeasureTheory UniformSpace
open scoped ContDiff Manifold Topology InnerProductSpace

namespace CannasHarness.Smooth.Ch17NativeScalarPoissonEnergy
open Ch17FlatTwoGaffney Ch17HodgeCovector Ch17HodgeOverlap Ch17VariableHodgeStar
  Ch17NativeCompactStokes Ch17NativeHarmonicOneFinite Ch17NativeDeRhamOneFinite
  Ch17CanonicalHodgePairing Ch17IntegratedAdjoint Ch17EuclideanStokes
  Ch17ManifoldHodgeLaplacian Ch30CartanPrincipal Ch17TopFormLinearity Ch17HodgePositivity

variable {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold 𝓘(ℝ,K) ∞ M]

/-- Locally constant functions are smooth, and their literal native scalar
differential vanishes. -/
theorem nativeLocallyConstant_zeroForm (f : M → ℝ) (hf : IsLocallyConstant f) :
    (nativeOneFunctionZeroForm f).IsSmooth ∧
      (nativeOneFunctionZeroForm f).exteriorDerivative = 0 := by
  have hS : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,ℝ) ∞ f := by
    intro p
    have he : f =ᶠ[𝓝 p] (fun _ : M => f p) := hf.eventually_eq p
    exact he.contMDiffAt_iff.2 contMDiffAt_const
  obtain ⟨h,hd⟩ := nativeOneFunctionZeroForm_differential f hS
  refine ⟨h,hd.trans ?_⟩
  funext p
  have he : f =ᶠ[𝓝 p] (fun _ : M => f p) := hf.eventually_eq p
  have hD : (show K →L[ℝ] ℝ from mfderiv 𝓘(ℝ,K) 𝓘(ℝ,ℝ) f p) = 0 :=
    (he.mfderiv_eq).trans mfderiv_const
  change ContinuousAlternatingMap.ofSubsingleton ℝ K ℝ (0 : Fin 1)
      (show K →L[ℝ] ℝ from mfderiv 𝓘(ℝ,K) 𝓘(ℝ,ℝ) f p) = 0
  refine (congrArg (ContinuousAlternatingMap.ofSubsingleton ℝ K ℝ (0 : Fin 1)) hD).trans ?_
  apply ContinuousAlternatingMap.ext
  intro v
  rfl


/-- Smooth literal zeroth-to-first differential, as a real linear map. -/
def nativeScalarDifferential :
    SmoothForms (E := K) (M := M) 0 →ₗ[ℝ] SmoothForms (E := K) (M := M) 1 where
  toFun A := ⟨(nativeDZeroIntoClosed A).val,(nativeDZeroIntoClosed A).property.1⟩
  map_add' A B := by
    apply Subtype.ext
    exact nativeExteriorDerivative_add A.val B.val A.property B.property
  map_smul' r A := by
    apply Subtype.ext
    exact nativeExteriorDerivative_smul r A.val

variable [T2Space M] [CompactSpace M]

/-- Geometry entering the actual scalar Dirichlet problem. -/
structure NativeScalarEnergyData (M : Type*) [TopologicalSpace M] [ChartedSpace K M]
    [IsManifold 𝓘(ℝ,K) ∞ M] where
  metric : RiemannianMetric K M
  positiveAtlas : PositiveAtlas (l2Frame 3) M
  metricSmooth : MetricCoefficientsSmooth (l2Frame 3) metric

local notation "Z" => SmoothForms (E := K) (M := M) 0
local notation "O" => SmoothForms (E := K) (M := M) 1

/-- The actual smooth codifferential of a smooth one-form. -/
def nativeScalarPoissonSource (G : NativeScalarEnergyData M) (A : O) : Z :=
  ⟨manifoldMetricCodifferential (l2Frame 3) (by decide : 0+1≤4) G.metric A.val,
    manifoldMetricCodifferential_isSmooth _ G.positiveAtlas _ G.metric G.metricSmooth _ A.property⟩

/-- On a compact manifold the actual Poisson source has zero pairing with
every locally constant test, including indicators of individual components. -/
theorem nativeScalarPoissonSource_locallyConstant (G : NativeScalarEnergyData M)
    (A : O) (f : M → ℝ) (hf : IsLocallyConstant f) :
    compactHodgePairing (volume : Measure K) (l2Frame 3) (rfl : 0+4=4) G.metric
      (nativeOneFunctionZeroForm f) (nativeScalarPoissonSource G A).val = 0 := by
  obtain ⟨hF,hD⟩ := nativeLocallyConstant_zeroForm f hf
  have h := nativeCompactHodgePairing_adjoint (l2Frame 3) G.positiveAtlas
    (rfl : 0+(3+1)=4) G.metric G.metricSmooth (nativeOneFunctionZeroForm f) A.val hF A.property
  rw [hD] at h
  have hz := nativeCompactHodgePairing_zero_right (l2Frame 3) G.positiveAtlas
    (rfl : 1+3=4) G.metric A.val
  change compactHodgePairing (volume : Measure K) (l2Frame 3) (rfl : 1+3=4) G.metric 0 A.val =
    compactHodgePairing (volume : Measure K) (l2Frame 3) (rfl : 0+4=4) G.metric
      (nativeOneFunctionZeroForm f) (nativeScalarPoissonSource G A).val at h
  exact h.symm.trans ((compactHodgePairing_symm (volume : Measure K) (l2Frame 3)
    G.positiveAtlas (rfl : 1+3=4) G.metric 0 A.val).trans hz)

/-- Literal indicator of one connected component is a valid smooth
zero-energy test. Pairing with it gives zero componentwise mass of the source. -/
theorem nativeScalarPoissonSource_componentMass (G : NativeScalarEnergyData M)
    (A : O) (p : M) :
    letI := Classical.propDecidable
    compactHodgePairing (volume : Measure K) (l2Frame 3) (rfl : 0+4=4) G.metric
      (nativeOneFunctionZeroForm ((connectedComponent p).indicator (fun _ ↦ (1:ℝ))))
      (nativeScalarPoissonSource G A).val = 0 := by
  classical
  letI : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (H := K) (M := M)
  apply nativeScalarPoissonSource_locallyConstant
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  by_cases hx : x ∈ connectedComponent p
  · filter_upwards [isOpen_connectedComponent.mem_nhds hx] with y hy
    simp only [Set.indicator_of_mem hy,Set.indicator_of_mem hx]
  · filter_upwards [isClosed_connectedComponent.isOpen_compl.mem_nhds
        (show x ∈ (connectedComponent p)ᶜ from hx)] with y hy
    simp only [Set.indicator_of_notMem (show y ∉ connectedComponent p from hy),
      Set.indicator_of_notMem hx]

/-- A separate type synonym equips actual smooth one-forms with their
compact Hodge energy, not a pointwise topology or norm. -/
def NativeSmoothOneEnergy (_G : NativeScalarEnergyData M) : Type _ :=
  SmoothForms (E := K) (M := M) 1

instance (G : NativeScalarEnergyData M) : AddCommGroup (NativeSmoothOneEnergy G) :=
  inferInstanceAs (AddCommGroup O)

instance (G : NativeScalarEnergyData M) : Module ℝ (NativeSmoothOneEnergy G) :=
  inferInstanceAs (Module ℝ O)

@[implicit_reducible]
private def symmetricRealBilinearCore {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hs : ∀ x y, P x y = P y x) (hn : ∀ x, 0 ≤ P x x)
    (hd : ∀ x, P x x = 0 → x = 0) : InnerProductSpace.Core ℝ V where
  inner := fun x y => P x y
  conj_inner_symm x y := hs y x
  re_inner_nonneg := hn
  add_left x y z := LinearMap.congr_fun (map_add P x y) z
  smul_left x y r := LinearMap.congr_fun (map_smul P r x) y
  definite := hd

@[implicit_reducible]
private def nativeOneEnergyCore (G : NativeScalarEnergyData M) :
    InnerProductSpace.Core ℝ (NativeSmoothOneEnergy G) := by
  let P : O →ₗ[ℝ] O →ₗ[ℝ] ℝ :=
    canonicalHodgePairing (rfl : 1+3=3+1) G.metric G.positiveAtlas G.metricSmooth
  have hS (A B : O) : P A B = P B A :=
    canonicalHodgePairing_symm (rfl : 1+3=3+1) G.metric G.positiveAtlas G.metricSmooth A B
  have hN (A : O) : 0 ≤ P A A :=
    canonicalHodgePairing_nonneg (rfl : 1+3=3+1) G.metric G.positiveAtlas G.metricSmooth A
  have hD (A : O) (h : P A A = 0) : A = 0 :=
    (canonicalHodgePairing_self_eq_zero_iff (rfl : 1+3=3+1) G.metric G.positiveAtlas G.metricSmooth A).1 h
  exact symmetricRealBilinearCore P hS hN hD

instance (G : NativeScalarEnergyData M) : NormedAddCommGroup (NativeSmoothOneEnergy G) :=
  (nativeOneEnergyCore G).toNormedAddCommGroup

@[implicit_reducible]
private def innerProdOfDefiniteCore {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V) :
    @InnerProductSpace ℝ V _ c.toNormedAddCommGroup.toSeminormedAddCommGroup := by
  letI : InnerProductSpace.Core ℝ V := c
  let d : PreInnerProductSpace.Core ℝ V := inferInstance
  exact InnerProductSpace.ofCore d

instance (G : NativeScalarEnergyData M) : InnerProductSpace ℝ (NativeSmoothOneEnergy G) :=
  innerProdOfDefiniteCore (nativeOneEnergyCore G)

/-- The genuine Hilbert completion of smooth one-forms with their actual
compact Hodge pairing. -/
def NativeOneL2 (G : NativeScalarEnergyData M) := Completion (NativeSmoothOneEnergy G)

instance (G : NativeScalarEnergyData M) : NormedAddCommGroup (NativeOneL2 G) :=
  inferInstanceAs (NormedAddCommGroup (Completion (NativeSmoothOneEnergy G)))

instance (G : NativeScalarEnergyData M) : InnerProductSpace ℝ (NativeOneL2 G) :=
  inferInstanceAs (InnerProductSpace ℝ (Completion (NativeSmoothOneEnergy G)))

instance (G : NativeScalarEnergyData M) : CompleteSpace (NativeOneL2 G) :=
  inferInstanceAs (CompleteSpace (Completion (NativeSmoothOneEnergy G)))

/-- The canonical inclusion of actual smooth one-forms. -/
def nativeSmoothOneToL2 (G : NativeScalarEnergyData M) : O →ₗ[ℝ] NativeOneL2 G := by
  let L : NativeSmoothOneEnergy G →L[ℝ] Completion (NativeSmoothOneEnergy G) :=
    Completion.toComplL (𝕜 := ℝ) (E := NativeSmoothOneEnergy G)
  exact L.toLinearMap

theorem nativeSmoothOneToL2_inner (G : NativeScalarEnergyData M) (A B : O) :
    ⟪nativeSmoothOneToL2 G A,nativeSmoothOneToL2 G B⟫_ℝ =
      compactHodgePairing (volume : Measure K) (l2Frame 3) (rfl : 1+3=4) G.metric A.val B.val := by
  change ⟪((show NativeSmoothOneEnergy G from A) : Completion (NativeSmoothOneEnergy G)),
      ((show NativeSmoothOneEnergy G from B) : Completion (NativeSmoothOneEnergy G))⟫_ℝ =
    ⟪(show NativeSmoothOneEnergy G from A),(show NativeSmoothOneEnergy G from B)⟫_ℝ
  exact Completion.inner_coe (𝕜 := ℝ) (E := NativeSmoothOneEnergy G) A B

/-- Literal gradient into ambient Hodge L². -/
def nativeScalarGradient (G : NativeScalarEnergyData M) : Z →ₗ[ℝ] NativeOneL2 G :=
  (nativeSmoothOneToL2 G).comp nativeScalarDifferential

/-- The energy space is the closure of actual smooth scalar gradients in
Hodge L². Thus it is complete and the gradient images are dense by definition. -/
def nativeScalarEnergySubspace (G : NativeScalarEnergyData M) : Submodule ℝ (NativeOneL2 G) :=
  (nativeScalarGradient G).range.topologicalClosure

instance (G : NativeScalarEnergyData M) : CompleteSpace (nativeScalarEnergySubspace G) :=
  (nativeScalarGradient G).range.isClosed_topologicalClosure.completeSpace_coe

theorem nativeScalarGradient_mem_energy (G : NativeScalarEnergyData M) (v : Z) :
    nativeScalarGradient G v ∈ nativeScalarEnergySubspace G :=
  (nativeScalarGradient G).range.le_topologicalClosure ⟨v,rfl⟩

/-- The unique weak solution's gradient, by the Hilbert orthogonal
projection onto the energy completion (the symmetric Lax–Milgram case). -/
def nativeScalarWeakGradient (G : NativeScalarEnergyData M) (A : O) : NativeOneL2 G :=
  (nativeScalarEnergySubspace G).starProjection (nativeSmoothOneToL2 G A)

theorem nativeScalarWeakGradient_mem_energy (G : NativeScalarEnergyData M) (A : O) :
    nativeScalarWeakGradient G A ∈ nativeScalarEnergySubspace G :=
  (nativeScalarEnergySubspace G).starProjection_apply_mem _

theorem nativeScalarWeakGradient_inner (G : NativeScalarEnergyData M) (A : O)
    (w : NativeOneL2 G) (hw : w ∈ nativeScalarEnergySubspace G) :
    ⟪nativeScalarWeakGradient G A,w⟫_ℝ = ⟪nativeSmoothOneToL2 G A,w⟫_ℝ := by
  have h := (nativeScalarEnergySubspace G).starProjection_inner_eq_zero
    (nativeSmoothOneToL2 G A) w hw
  rw [inner_sub_left,sub_eq_zero] at h
  exact h.symm

/-- Actual weak Poisson equation against every smooth scalar test:
the right hand side is the native compact pairing with the true δ₁α. -/
theorem nativeScalarWeakGradient_variational (G : NativeScalarEnergyData M) (A : O) (v : Z) :
    ⟪nativeScalarWeakGradient G A,nativeScalarGradient G v⟫_ℝ =
      compactHodgePairing (volume : Measure K) (l2Frame 3) (rfl : 0+4=4) G.metric
        v.val (nativeScalarPoissonSource G A).val := by
  rw [nativeScalarWeakGradient_inner G A _ (nativeScalarGradient_mem_energy G v)]
  change ⟪nativeSmoothOneToL2 G A,nativeSmoothOneToL2 G (nativeScalarDifferential v)⟫_ℝ = _
  rw [nativeSmoothOneToL2_inner,compactHodgePairing_symm (volume : Measure K) (l2Frame 3)
    G.positiveAtlas (rfl : 1+3=4) G.metric]
  exact nativeCompactHodgePairing_adjoint (l2Frame 3) G.positiveAtlas (rfl : 0+(3+1)=4)
    G.metric G.metricSmooth v.val A.val v.property A.property

/-- Energy estimate for the genuine Hilbert weak solution. -/
theorem nativeScalarWeakGradient_norm_le (G : NativeScalarEnergyData M) (A : O) :
    ‖nativeScalarWeakGradient G A‖ ≤ ‖nativeSmoothOneToL2 G A‖ :=
  (nativeScalarEnergySubspace G).norm_starProjection_apply_le _

/-- The variational solution is unique in the energy completion. -/
theorem nativeScalarWeakGradient_unique (G : NativeScalarEnergyData M) (A : O)
    (u : NativeOneL2 G) (hu : u ∈ nativeScalarEnergySubspace G)
    (he : ∀ w ∈ nativeScalarEnergySubspace G,
      ⟪u,w⟫_ℝ = ⟪nativeSmoothOneToL2 G A,w⟫_ℝ) :
    u = nativeScalarWeakGradient G A := by
  let v := nativeScalarWeakGradient G A
  have hd : u-v ∈ nativeScalarEnergySubspace G :=
    (nativeScalarEnergySubspace G).sub_mem hu (nativeScalarWeakGradient_mem_energy G A)
  have hz : ⟪u-v,u-v⟫_ℝ = 0 := by
    rw [inner_sub_left,he _ hd,nativeScalarWeakGradient_inner G A _ hd,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)


/-- Dense smooth test functions already characterize the weak solution. -/
theorem nativeScalarWeakGradient_unique_smooth_tests (G : NativeScalarEnergyData M)
    (A : O) (u : NativeOneL2 G) (hu : u ∈ nativeScalarEnergySubspace G)
    (he : ∀ v : Z, ⟪u,nativeScalarGradient G v⟫_ℝ =
      compactHodgePairing (volume : Measure K) (l2Frame 3) (rfl : 0+4=4) G.metric
        v.val (nativeScalarPoissonSource G A).val) :
    u = nativeScalarWeakGradient G A := by
  apply nativeScalarWeakGradient_unique G A u hu
  let S : Set (NativeOneL2 G) :=
    {w | ⟪u,w⟫_ℝ = ⟪nativeSmoothOneToL2 G A,w⟫_ℝ}
  have hS : IsClosed S := isClosed_eq
    (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  have hs : ((nativeScalarGradient G).range : Set (NativeOneL2 G)) ⊆ S := by
    rintro w ⟨v,rfl⟩
    change ⟪u,nativeScalarGradient G v⟫_ℝ = _
    rw [he v,← nativeScalarWeakGradient_variational G A v]
    exact nativeScalarWeakGradient_inner G A _ (nativeScalarGradient_mem_energy G v)
  exact fun w hw => closure_minimal hs hS hw


/-- Existence and uniqueness in the actual completed scalar Dirichlet
space, with the literal smooth source tested against all smooth scalars. -/
theorem existsUnique_nativeScalarPoissonEnergy (G : NativeScalarEnergyData M) (A : O) :
    ∃! u : nativeScalarEnergySubspace G, ∀ v : Z,
      ⟪u.val,nativeScalarGradient G v⟫_ℝ =
        compactHodgePairing (volume : Measure K) (l2Frame 3) (rfl : 0+4=4)
          G.metric v.val (nativeScalarPoissonSource G A).val := by
  refine ⟨⟨nativeScalarWeakGradient G A,nativeScalarWeakGradient_mem_energy G A⟩,
    nativeScalarWeakGradient_variational G A,?_⟩
  intro u hu
  apply Subtype.ext
  exact nativeScalarWeakGradient_unique_smooth_tests G A u.val u.property hu

/-- The scalar energy solution is a limit of the actual gradients of a
sequence of genuine smooth zero-forms. -/
theorem nativeScalarWeakGradient_approx (G : NativeScalarEnergyData M) (A : O) :
    ∃ v : ℕ → Z, Tendsto (fun n => nativeScalarGradient G (v n)) atTop
      (𝓝 (nativeScalarWeakGradient G A)) := by
  classical
  have h : nativeScalarWeakGradient G A ∈
      closure ((nativeScalarGradient G).range : Set (NativeOneL2 G)) :=
    nativeScalarWeakGradient_mem_energy G A
  obtain ⟨ds,hds,ht⟩ := mem_closure_iff_seq_limit.mp h
  choose v hv using hds
  exact ⟨v, ht.congr fun n => (hv n).symm⟩

/-- The weak gradient is represented by a given smooth function precisely
when that actual smooth function solves the literal scalar Poisson equation. -/
theorem nativeScalarWeakGradient_eq_gradient_iff_poisson (G : NativeScalarEnergyData M)
    (A : O) (f : Z) :
    nativeScalarWeakGradient G A = nativeScalarGradient G f ↔
      manifoldHodgeLaplacian (l2Frame 3) G.metric 0 (Nat.zero_le 4) f.val =
        (nativeScalarPoissonSource G A).val := by
  let L := nativeScalarPoissonSource G (nativeScalarDifferential f)
  have hL : manifoldHodgeLaplacian (l2Frame 3) G.metric 0 (Nat.zero_le 4) f.val = L.val :=
    manifoldLaplacian_zero_eq (l2Frame 3) G.metric (by decide : (1:ℕ)≤4) f.val
  have hE (v : Z) :
      ⟪nativeScalarGradient G f,nativeScalarGradient G v⟫_ℝ =
        compactHodgePairing (volume : Measure K) (l2Frame 3) (rfl : 0+4=4) G.metric v.val L.val := by
    change ⟪nativeSmoothOneToL2 G (nativeScalarDifferential f),
      nativeSmoothOneToL2 G (nativeScalarDifferential v)⟫_ℝ = _
    rw [nativeSmoothOneToL2_inner,compactHodgePairing_symm (volume : Measure K) (l2Frame 3)
      G.positiveAtlas (rfl : 1+3=4) G.metric]
    exact nativeCompactHodgePairing_adjoint (l2Frame 3) G.positiveAtlas (rfl : 0+(3+1)=4)
      G.metric G.metricSmooth v.val (nativeScalarDifferential f).val
      v.property (nativeScalarDifferential f).property
  constructor
  · rw [hL]
    intro h
    let A₀ := nativeScalarPoissonSource G A
    let P := canonicalHodgePairing (rfl : 0+4=3+1) G.metric G.positiveAtlas G.metricSmooth
    have htest (v : Z) : P v L = P v A₀ := by
      rw [canonicalHodgePairing_apply,canonicalHodgePairing_apply,← hE,← h]
      exact nativeScalarWeakGradient_variational G A v
    let v := L-A₀
    have hv : P v v = 0 := by
      change P v (L-A₀) = 0
      exact (map_sub (P v) L A₀).trans (sub_eq_zero.mpr (htest v))
    have hz := (canonicalHodgePairing_self_eq_zero_iff (rfl : 0+4=3+1) G.metric
      G.positiveAtlas G.metricSmooth v).1 hv
    exact congrArg Subtype.val (sub_eq_zero.mp hz)
  · intro h
    have h' : L.val = (nativeScalarPoissonSource G A).val := hL.symm.trans h
    symm
    apply nativeScalarWeakGradient_unique_smooth_tests G A _ (nativeScalarGradient_mem_energy G f)
    intro v
    rw [hE,h']

/-- A smooth scalar has zero Dirichlet energy precisely when it is locally
constant. The converse uses the genuine local derivative theorem. -/
theorem nativeScalarDifferential_eq_zero_iff_locallyConstant (v : Z) :
    nativeScalarDifferential v = 0 ↔ IsLocallyConstant (nativeZeroFormFunction v.val) := by
  constructor
  · intro hv
    have hd : v.val.exteriorDerivative = 0 :=
      congrArg (fun z : O => z.val) hv
    have hprim : NativeOnePrimitiveOn 0 univ (nativeZeroFormFunction v.val) := by
      simpa only [hd] using nativeZeroFormFunction_isPrimitive v.val v.property
    have hz : NativeOnePrimitiveOn (0 : Form K M 1) univ (fun _ : M => (0:ℝ)) := by
      refine ⟨contMDiffOn_const,fun p _ z => ?_⟩
      simp only [mfderiv_const,zero_apply]
      rfl
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro p
    obtain ⟨C,hC,-⟩ := NativeOneChartBall.exists_subset_nhds p
      (Filter.univ_mem : (univ : Set M) ∈ 𝓝 p)
    have hp : p ∈ C.region := hC ▸ C.center_mem_region
    filter_upwards [C.isOpen_region.mem_nhds hp] with q hq
    simpa only [sub_zero] using
      nativeOnePrimitive_difference_constant C (hprim.mono (subset_univ _))
        (hz.mono (subset_univ _)) q p hq hp
  · intro hl
    apply Subtype.ext
    have h := (nativeLocallyConstant_zeroForm (nativeZeroFormFunction v.val) hl).2
    rw [nativeOneFunctionZeroForm_nativeZeroFormFunction] at h
    exact h



/-- The actual compact Hodge Hilbert embedding is injective on smooth forms. -/
theorem nativeSmoothOneToL2_injective (G : NativeScalarEnergyData M) :
    Function.Injective (nativeSmoothOneToL2 G) := by
  intro a b h
  change (↑(show NativeSmoothOneEnergy G from a) : Completion (NativeSmoothOneEnergy G)) =
    ↑(show NativeSmoothOneEnergy G from b) at h
  exact Completion.coe_injective (NativeSmoothOneEnergy G) h

/-- Exactly locally constant smooth scalars are lost in Dirichlet energy;
this identifies the null space before completing. -/
theorem nativeScalarGradient_eq_zero_iff_locallyConstant (G : NativeScalarEnergyData M) (v : Z) :
    nativeScalarGradient G v = 0 ↔ IsLocallyConstant (nativeZeroFormFunction v.val) := by
  have he : nativeScalarGradient G v = 0 ↔ nativeScalarDifferential v = 0 := by
    change nativeSmoothOneToL2 G (nativeScalarDifferential v) = 0 ↔ _
    exact ⟨fun h => nativeSmoothOneToL2_injective G (h.trans (map_zero (nativeSmoothOneToL2 G)).symm),
      fun h => by rw [h,map_zero]⟩
  exact he.trans (nativeScalarDifferential_eq_zero_iff_locallyConstant v)

/-- Smooth scalars modulo the exact zero-energy kernel, realized as a
dense linear image in the energy subspace. -/
def nativeScalarEnergyTest (G : NativeScalarEnergyData M) :
    Z →ₗ[ℝ] nativeScalarEnergySubspace G :=
  LinearMap.codRestrict _ (nativeScalarGradient G) (nativeScalarGradient_mem_energy G)

theorem nativeScalarEnergyTest_denseRange (G : NativeScalarEnergyData M) :
    DenseRange (nativeScalarEnergyTest G) := by
  intro u
  rw [closure_subtype]
  have he : (Subtype.val : nativeScalarEnergySubspace G → NativeOneL2 G) ''
      Set.range (nativeScalarEnergyTest G) = (nativeScalarGradient G).range := by
    ext x
    constructor
    · rintro ⟨y,⟨v,rfl⟩,rfl⟩
      exact ⟨v,rfl⟩
    · rintro ⟨v,rfl⟩
      exact ⟨nativeScalarEnergyTest G v,⟨v,rfl⟩,rfl⟩
  rw [he]
  exact u.property


section CoordinateEnergy
open Ch17HodgeStar Ch17NativeChartDensity Ch17TopFormChartIntegral
  Ch17TopFormPartition Ch17CompactTopIntegral Ch17CoordinateWedge

private def scalarZeroEvaluation : AlternatingFiber K 0 →L[ℝ] ℝ :=
  ContinuousAlternatingMap.apply ℝ K ℝ (fun i : Fin 0 => Fin.elim0 i)

private theorem scalarZeroEvaluation_chart (f : Form K M 0) (p : M) (y : K) :
    scalarZeroEvaluation (Form.inChart f p y) =
      nativeZeroFormFunction f ((chartAt K p).symm y) := by
  unfold scalarZeroEvaluation nativeZeroFormFunction Form.inChart
  change f ((chartAt K p).symm y) _ = f ((chartAt K p).symm y) _
  apply congrArg _
  funext i
  exact Fin.elim0 i

/-- At any actual chart point, the native scalar gradient is literally
the ordinary Fréchet derivative of the pulled-back smooth scalar. -/
theorem nativeScalarDifferential_chart_eval (f : Z) (p : M)
    {y : K} (hy : y ∈ (chartAt K p).target) (v : Fin 1 → K) :
    Form.inChart (nativeScalarDifferential f).val p y v =
      fderiv ℝ (nativeZeroFormFunction f.val ∘ (chartAt K p).symm) y (v 0) := by
  let e := chartAt K p
  let S := e.target
  let F := Form.inChart f.val p
  have hs : S ∈ 𝓝 y := e.open_target.mem_nhds hy
  have hF : DifferentiableWithinAt ℝ F S y :=
    (f.property p y hy).differentiableWithinAt (by simp)
  have hD := scalarZeroEvaluation.hasFDerivAt.comp_hasFDerivWithinAt y hF.hasFDerivWithinAt
  have heq : scalarZeroEvaluation ∘ F = nativeZeroFormFunction f.val ∘ e.symm :=
    funext (scalarZeroEvaluation_chart f.val p)
  change Form.inChart f.val.exteriorDerivative p y v = _
  rw [realExteriorDerivative_inChart f.val f.property p hy]
  rw [extDerivWithin,ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_one]
  simp only [Fin.val_zero,pow_zero,one_zsmul]
  rw [← heq,← fderivWithin_of_mem_nhds hs,
    hD.fderivWithin (e.open_target.uniqueDiffOn y hy)]
  change fderivWithin ℝ F S y (v 0) _ = fderivWithin ℝ F S y (v 0) _
  apply congrArg _
  funext i
  exact Fin.elim0 i

/-- The actual bilinear Dirichlet density is the metric cotangent pairing
of ordinary chart derivatives times the native Riemannian volume density.
No smooth choice of the pointwise orthonormal frame is needed. -/
theorem nativeScalarDirichlet_chart_density (G : NativeScalarEnergyData M)
    (p : M) {y : K} (hy : y ∈ (chartAt K p).target) (c : Basis (Fin 4) ℝ K)
    (hc : (metricInChart G.metric p y).bilinear = c.toDual)
    (hO : c.orientation = (l2Frame 3).orientation) (f v : Z) :
    topFormCoefficient (l2Frame 3)
      (formWedgeTo (l2Frame 3) (rfl : 1+3=4) (nativeScalarDifferential f).val
        (manifoldHodgeStar (l2Frame 3) (rfl : 1+3=4) G.metric
          (nativeScalarDifferential v).val)) p y =
      nativeRiemannianChartDensity (l2Frame 3) G.metric p y *
        ∑ i : Index 4 1,
          fderiv ℝ (nativeZeroFormFunction f.val ∘ (chartAt K p).symm) y ((basisTuple c i) 0) *
          fderiv ℝ (nativeZeroFormFunction v.val ∘ (chartAt K p).symm) y ((basisTuple c i) 0) := by
  rw [topFormCoefficient_hodgePairing_eq (l2Frame 3) c G.positiveAtlas
    (rfl : 1+3=4) G.metric _ _ p hy hc hO]
  rw [nativeRiemannianChartDensity,gramDensity_eq_det_orthonormal _ c _ hc hO]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [nativeScalarDifferential_chart_eval f p hy,nativeScalarDifferential_chart_eval v p hy]


/-- Degree-zero compact Hodge pairing integrates the literal product
against the actual Riemannian volume form. -/
theorem nativeScalarHodgePairing_eq_volume (G : NativeScalarEnergyData M) (f v : Form K M 0) :
    compactHodgePairing (volume : Measure K) (l2Frame 3) (rfl : 0+4=4) G.metric f v =
      compactTopIntegral (volume : Measure K) (l2Frame 3)
        (weightForm (fun x => nativeZeroFormFunction f x * nativeZeroFormFunction v x)
          (nativeRiemannianVolumeFormFour (l2Frame 3) G.metric)) := by
  classical
  unfold compactHodgePairing
  congr 1
  apply form_eq_of_inChart
  intro p y hy
  apply topCovector_ext (l2Frame 3)
  change topFormCoefficient (l2Frame 3)
    (formWedgeTo (l2Frame 3) (rfl : 0+4=4) f (manifoldHodgeStar (l2Frame 3)
      (rfl : 0+4=4) G.metric v)) p y = _
  obtain ⟨c,hc,hO⟩ := metric_exists_oriented_orthonormal_basis
    (l2Frame 3) (metricInChart G.metric p y)
  rw [topFormCoefficient_hodgePairing_eq (l2Frame 3) c G.positiveAtlas
    (rfl : 0+4=4) G.metric f v p hy hc hO]
  have hidx (i : Index 4 0) : i = emptyIndex 4 :=
    Subtype.ext (Finset.card_eq_zero.mp i.property)
  have hY (g : Form K M 0) (i : Index 4 0) :
      Form.inChart g p y (basisTuple c i) = nativeZeroFormFunction g ((chartAt K p).symm y) := by
    have hv : basisTuple c i = (fun j : Fin 0 => Fin.elim0 j) := by
      funext j
      exact Fin.elim0 j
    rw [hv]
    exact scalarZeroEvaluation_chart g p y
  rw [Finset.sum_eq_single (emptyIndex 4)
      (fun i _ hi => (hi (hidx i)).elim) (fun h => (h (Finset.mem_univ _)).elim),
    hY,hY,← gramDensity_eq_det_orthonormal (l2Frame 3) c _ hc hO]
  change _ = topFormCoefficient (l2Frame 3) (weightForm
    (fun x => nativeZeroFormFunction f x * nativeZeroFormFunction v x)
    (nativeRiemannianVolumeFormFour (l2Frame 3) G.metric)) p y
  rw [topFormCoefficient_weight,nativeVolumeForm_chartCoefficient (l2Frame 3) G.positiveAtlas G.metric p hy]
  exact mul_comm _ _

/-- In particular the source has actual zero integral on each connected
component, expressed with the compact intrinsic volume form and indicator. -/
theorem nativeScalarPoissonSource_component_volume_zero (G : NativeScalarEnergyData M)
    (A : O) (p : M) :
    letI := Classical.propDecidable
    compactTopIntegral (volume : Measure K) (l2Frame 3)
      (weightForm (fun x => ((connectedComponent p).indicator (fun _ ↦ (1:ℝ))) x *
        nativeZeroFormFunction (nativeScalarPoissonSource G A).val x)
        (nativeRiemannianVolumeFormFour (l2Frame 3) G.metric)) = 0 := by
  classical
  have h := nativeScalarPoissonSource_componentMass G A p
  rw [nativeScalarHodgePairing_eq_volume] at h
  exact h

end CoordinateEnergy


section LocalNorm
open Ch17HodgeStar Ch17NativeChartDensity Ch17TopFormChartIntegral Ch17CoordinateWedge
  Ch17NativeFiniteCover Ch17CompactTopIntegral

local notation "B₄" => Basis (Fin 4) ℝ K
local notation "Alt" => NativeAlt K
local notation "λ₄" => (volume : Measure K)

/-- Pointwise coefficient of the actual native one-form pairing. -/
def nativeChartOneHodgeQuadratic (b : B₄) (m : PositiveInnerProduct K) (A : Alt 1) : ℝ :=
  wedgeCAM b A (coordinateHodgeStar b (rfl : 1+3=4) (gramOfMetric b m) A) b

/-- The chart formula is genuinely the top coefficient of the original
manifold A ∧ *A. -/
theorem nativeOneHodge_chartCoefficient (b : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (A : Form K M 1) (p : M)
    {y : K} (hy : y ∈ (chartAt K p).target) :
    topFormCoefficient b (formWedgeTo b (rfl : 1+3=4) A
      (manifoldHodgeStar b (rfl : 1+3=4) g A)) p y =
      nativeChartOneHodgeQuadratic b (metricInChart g p y) (Form.inChart A p y) := by
  change Form.inChart (formWedge b A (manifoldHodgeStar b (rfl : 1+3=4) g A)) p y b = _
  rw [formWedge_inChart,manifoldHodgeStar_inChart b ho (rfl : 1+3=4) g A p hy]
  rfl

private theorem scalarEnergyInverseChartMDiff (p : M) :
    (chartAt K p).MDifferentiable 𝓘(ℝ,K) 𝓘(ℝ,K) := by
  constructor
  · intro x hx
    have h : ContMDiffAt 𝓘(ℝ,K) 𝓘(ℝ,K) ∞ (chartAt K p) x :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hx
    exact (h.mdifferentiableAt (by simp)).mdifferentiableWithinAt
  · intro y hy
    have h : ContMDiffAt 𝓘(ℝ,K) 𝓘(ℝ,K) ∞ (chartAt K p).symm y :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hy
    exact (h.mdifferentiableAt (by simp)).mdifferentiableWithinAt

/-- Every actual model covector is attainable at a chart point. Only
pointwise readback is needed, so no global smooth extension is claimed. -/
private theorem scalarEnergyChartCovector_exists_form (p : M) (y : K)
    (hy : y ∈ (chartAt K p).target) (α : Alt 1) :
    ∃ A : Form K M 1, Form.inChart A p y = α := by
  let e : K ≃L[ℝ] K := (scalarEnergyInverseChartMDiff p).symm.mfderiv hy
  let A : Form K M 1 := fun _ ↦ α.compContinuousLinearMap e.symm.toContinuousLinearMap
  refine ⟨A,?_⟩
  ext v
  change α (fun i ↦ e.symm (e (v i))) = α v
  simp

/-- Exact norm-squared formula in any oriented pointwise orthonormal
frame. There is no differentiability assumption on the choice of frame. -/
theorem nativeChartOneHodgeQuadratic_eq_orthonormal (b c : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (p : M) {y : K} (hy : y ∈ (chartAt K p).target)
    (hc : (metricInChart g p y).bilinear = c.toDual) (hor : c.orientation = b.orientation)
    (α : Alt 1) :
    nativeChartOneHodgeQuadratic b (metricInChart g p y) α =
      (nativeRiemannianChartDensity b g p y) *
        ∑ i : Index 4 1, (α (basisTuple c i))^2 := by
  obtain ⟨A,hA⟩ := scalarEnergyChartCovector_exists_form p y hy α
  have hh := topFormCoefficient_hodgePairing_eq b c ho (rfl : 1+3=4) g A A p hy hc hor
  rw [nativeOneHodge_chartCoefficient b ho g A p hy,hA] at hh
  unfold nativeRiemannianChartDensity
  rw [hh,gramDensity_eq_det_orthonormal b c _ hc hor]
  simp only [pow_two]

theorem nativeChartOneHodgeQuadratic_pos (b : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (p : M) {y : K} (hy : y ∈ (chartAt K p).target)
    (α : Alt 1) :
    0 ≤ nativeChartOneHodgeQuadratic b (metricInChart g p y) α ∧
      (0 < nativeChartOneHodgeQuadratic b (metricInChart g p y) α ↔ α ≠ 0) := by
  obtain ⟨A,hA⟩ := scalarEnergyChartCovector_exists_form p y hy α
  have hh := topFormCoefficient_hodgePairing_self b ho (rfl : 1+3=4) g A p hy
  rw [nativeOneHodge_chartCoefficient b ho g A p hy,hA] at hh
  exact hh

private def scalarEnergyTopEval (b : B₄) : Alt 4 →L[ℝ] ℝ :=
  (show Alt 4 →ₗ[ℝ] ℝ from
    { toFun := fun A ↦ A b
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }).mkContinuous
      (∏ i, ‖b i‖) (fun A ↦ (A.le_opNorm b).trans_eq (mul_comm _ _))

/-- Joint continuity in the model chart point and the covector variable,
without choosing a smoothly varying orthonormal basis. -/
theorem nativeChartOneHodgeQuadratic_continuousOn (b : B₄) (g : RiemannianMetric K M)
    (hg : MetricCoefficientsSmooth b g) (p : M) :
    ContinuousOn (fun z : K × Alt 1 ↦ nativeChartOneHodgeQuadratic b
      (metricInChart g p z.1) z.2) ((chartAt K p).target ×ˢ (univ : Set (Alt 1))) := by
  let V := (chartAt K p).target ×ˢ (univ : Set (Alt 1))
  let m (z : K × Alt 1) := metricInChart g p z.1
  let S (z : K × Alt 1) := coordinateHodgeStar b (rfl : 1+3=4) (gramOfMetric b (m z)) z.2
  let W : Alt 1 →L[ℝ] Alt 3 →L[ℝ] Alt 4 := wedgeCAMCLM b
  have hM : ∀ i j, ContDiffOn ℝ ∞ (fun z ↦ (m z).bilinear (b i) (b j)) V := by
    intro i j
    have hh : ContDiffOn ℝ ∞ (fun y ↦ (metricInChart g p y).bilinear (b i) (b j))
        (chartAt K p).target := hg p i j
    exact hh.comp contDiff_fst.contDiffOn (fun _ hz ↦ hz.1)
  have hS : ContDiffOn ℝ ∞ S V :=
    coordinateHodgeStar_smooth_of_metric b (rfl : 1+3=4) m Prod.snd V hM contDiff_snd.contDiffOn
  have hW : ContinuousOn (fun z : K × Alt 1 ↦ W z.2) V :=
    (W.continuous.comp continuous_snd).continuousOn
  exact (scalarEnergyTopEval b).continuous.comp_continuousOn (hW.clm_apply hS.continuousOn)


private theorem scalarEnergyChartQuadratic_smul (b : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (p : M) {y : K} (hy : y ∈ (chartAt K p).target)
    (t : ℝ) (α : Alt 1) :
    nativeChartOneHodgeQuadratic b (metricInChart g p y) (t • α) =
      t^2 * nativeChartOneHodgeQuadratic b (metricInChart g p y) α := by
  obtain ⟨c,hc,hor⟩ := metric_exists_oriented_orthonormal_basis b (metricInChart g p y)
  rw [nativeChartOneHodgeQuadratic_eq_orthonormal b c ho g p hy hc hor (t • α),
    nativeChartOneHodgeQuadratic_eq_orthonormal b c ho g p hy hc hor α]
  simp only [ContinuousAlternatingMap.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
  ring

private def scalarEnergyNormalizedCovector (α : Alt 1) : Alt 1 := (‖α‖)⁻¹ • α

private theorem scalarEnergyNormalizedCovector_mem_sphere (α : Alt 1) (hα : α ≠ 0) :
    scalarEnergyNormalizedCovector α ∈ Metric.sphere (0 : Alt 1) 1 := by
  have hn : 0 < ‖α‖ := norm_pos_iff.mpr hα
  change dist (scalarEnergyNormalizedCovector α) 0 = 1
  rw [dist_zero_right,scalarEnergyNormalizedCovector,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hn),inv_mul_cancel₀ hn.ne']

private theorem scalarEnergyCovector_eq_norm_smul (α : Alt 1) (hα : α ≠ 0) :
    α = ‖α‖ • scalarEnergyNormalizedCovector α := by
  have hn : ‖α‖ ≠ 0 := (norm_pos_iff.mpr hα).ne'
  rw [scalarEnergyNormalizedCovector,smul_smul,mul_inv_cancel₀ hn,one_smul]

/-- Uniform pointwise equivalence between the true Hodge energy density
and the fixed model covector norm on a compact chart set. Compactness is
applied on the product with the actual finite-dimensional unit sphere. -/
theorem nativeChartOneHodgeQuadratic_bounds_compact (b : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (hg : MetricCoefficientsSmooth b g) (p : M) {s : Set K}
    (hsc : IsCompact s) (hsn : s.Nonempty) (hs : s ⊆ (chartAt K p).target) :
    ∃ a > 0, ∃ B > 0, ∀ y ∈ s, ∀ α : Alt 1,
      a*‖α‖^2 ≤ nativeChartOneHodgeQuadratic b (metricInChart g p y) α ∧
      nativeChartOneHodgeQuadratic b (metricInChart g p y) α ≤ B*‖α‖^2 := by
  letI : FiniteDimensional ℝ (Alt 1) :=
    FiniteDimensional.of_injective (exteriorEquivCAM b 1).symm.toLinearMap
      (exteriorEquivCAM b 1).symm.injective
  let σ := Metric.sphere (0 : Alt 1) 1
  let P := s ×ˢ σ
  let Q (z : K × Alt 1) := nativeChartOneHodgeQuadratic b (metricInChart g p z.1) z.2
  let i : Index 4 1 := ⟨{0}, by simp⟩
  let α₀ := basisCovector b i
  have hα₀ : α₀ ≠ 0 := by
    intro h
    have hh : α₀ (basisTuple b i) = 1 := by
      change basisCovector b i (basisTuple b i) = _
      rw [basisCovector_basisTuple,if_pos rfl]
    rw [h] at hh
    exact zero_ne_one hh
  have hPc : IsCompact P := hsc.prod (isCompact_sphere _ _)
  have hPn : P.Nonempty := hsn.prod ⟨scalarEnergyNormalizedCovector α₀,scalarEnergyNormalizedCovector_mem_sphere α₀ hα₀⟩
  have hQc : ContinuousOn Q P :=
    (nativeChartOneHodgeQuadratic_continuousOn b g hg p).mono
      (fun _ hz ↦ ⟨hs hz.1,mem_univ _⟩)
  have hp (z : K × Alt 1) (hz : z ∈ P) : 0 < Q z := by
    have hzn : ‖z.2‖ = 1 := by
      simpa only [dist_zero_right] using (show dist z.2 0 = 1 from hz.2)
    have hneq : z.2 ≠ 0 := by
      intro hh
      simp [hh] at hzn
    exact (nativeChartOneHodgeQuadratic_pos b ho g p (hs hz.1) z.2).2.mpr hneq
  obtain ⟨z₁,hz₁,hmin⟩ := hPc.exists_isMinOn hPn hQc
  obtain ⟨z₂,hz₂,hmax⟩ := hPc.exists_isMaxOn hPn hQc
  refine ⟨Q z₁,hp z₁ hz₁,Q z₂,hp z₂ hz₂,?_⟩
  intro y hy α
  by_cases hα : α = 0
  · subst α
    have hzero : nativeChartOneHodgeQuadratic b (metricInChart g p y) 0 = 0 := by
      have h := scalarEnergyChartQuadratic_smul b ho g p (hs hy) 0 (0 : Alt 1)
      simpa using h
    simp [hzero]
  · have hv : (y,scalarEnergyNormalizedCovector α) ∈ P := ⟨hy,scalarEnergyNormalizedCovector_mem_sphere α hα⟩
    have h₁ : Q z₁ ≤ Q (y,scalarEnergyNormalizedCovector α) := hmin hv
    have h₂ : Q (y,scalarEnergyNormalizedCovector α) ≤ Q z₂ := hmax hv
    have he : nativeChartOneHodgeQuadratic b (metricInChart g p y) α =
        ‖α‖^2 * Q (y,scalarEnergyNormalizedCovector α) := by
      conv_lhs => rw [scalarEnergyCovector_eq_norm_smul α hα]
      exact scalarEnergyChartQuadratic_smul b ho g p (hs hy) ‖α‖ (scalarEnergyNormalizedCovector α)
    rw [he]
    exact ⟨by rw [mul_comm (Q z₁)]; exact mul_le_mul_of_nonneg_left h₁ (sq_nonneg _),
      by rw [mul_comm (Q z₂)]; exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)⟩

/-- A genuine compact chart bound from the global smooth Hodge one-norm
to the unweighted local coordinate one-norm, uniform in the one-form. -/
theorem nativeChartOneL2_sq_le_global (G : NativeScalarEnergyData M) (p : M)
    {S : Set K} (hSc : IsCompact S) (hSn : S.Nonempty)
    (hS : S ⊆ (chartAt K p).target) :
    ∃ a > 0, ∀ A : O,
      a * (∫ y in S, ‖Form.inChart A.val p y‖ ^ 2 ∂λ₄) ≤ ‖nativeSmoothOneToL2 G A‖ ^ 2 := by
  let b := l2Frame 3
  let g := G.metric
  let ho := G.positiveAtlas
  let hg := G.metricSmooth
  obtain ⟨a,ha,_,_,hh⟩ := nativeChartOneHodgeQuadratic_bounds_compact b ho g hg p hSc hSn hS
  refine ⟨a,ha,fun A => ?_⟩
  let N (y : K) := ‖Form.inChart A.val p y‖ ^ 2
  let T := formWedgeTo b (rfl : 1+3=4) A.val (manifoldHodgeStar b (rfl : 1+3=4) g A.val)
  have hTs : T.IsSmooth :=
    formWedgeTo_isSmooth b (rfl : 1+3=4) A.val _ A.property
      (manifoldHodgeStar_isSmooth b ho (rfl : 1+3=4) g hg A.val A.property)
  have hN : IntegrableOn N S λ₄ :=
    (((A.property p).continuousOn.mono hS).norm.pow 2).integrableOn_compact hSc
  have hTloc : IntegrableOn (topFormCoefficient b T p) S λ₄ :=
    ((topFormCoefficient_isSmooth b T hTs p).continuousOn.mono hS).integrableOn_compact hSc
  have hbound : (∫ y in S, a*N y ∂λ₄) ≤ topFormChartIntegral λ₄ b T p S := by
    apply setIntegral_mono_on (hN.const_mul a) hTloc hSc.measurableSet
    intro y hy
    change a * N y ≤ topFormCoefficient b T p y
    rw [show topFormCoefficient b T p y =
      nativeChartOneHodgeQuadratic b (metricInChart g p y) (Form.inChart A.val p y) from
        nativeOneHodge_chartCoefficient b ho g A.val p (hS hy)]
    exact (hh y hy (Form.inChart A.val p y)).1
  rw [integral_const_mul] at hbound
  refine hbound.trans (le_trans (topFormChartIntegral_le_compact b ho T hTs ?_ p hSc hS) ?_)
  · intro q y hy
    exact (topFormCoefficient_hodgePairing_self b ho (rfl : 1+3=4) g A.val q hy).1
  · have hn := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) (nativeSmoothOneToL2 G A)
    change ‖nativeSmoothOneToL2 G A‖ ^ 2 =
      ⟪nativeSmoothOneToL2 G A,nativeSmoothOneToL2 G A⟫_ℝ at hn
    rw [nativeSmoothOneToL2_inner G A A] at hn
    exact hn.ge

/-- The true Dirichlet norm controls the L² norm of the literal coordinate
derivative on a real compact chart. This is a local analytic input for
realizing the completed-energy element as a distributional scalar. -/
theorem nativeScalarChartDerivative_L2_sq_le_energy (G : NativeScalarEnergyData M) (p : M)
    {S : Set K} (hSc : IsCompact S) (hSn : S.Nonempty)
    (hS : S ⊆ (chartAt K p).target) :
    ∃ a > 0, ∀ f : Z, a * (∫ y in S,
      ‖fderiv ℝ (nativeZeroFormFunction f.val ∘ (chartAt K p).symm) y‖ ^ 2 ∂λ₄) ≤
      ‖nativeScalarGradient G f‖ ^ 2 := by
  obtain ⟨a,ha,h⟩ := nativeChartOneL2_sq_le_global G p hSc hSn hS
  refine ⟨a,ha,fun f => ?_⟩
  have hN : EqOn
      (fun y ↦ ‖fderiv ℝ (nativeZeroFormFunction f.val ∘ (chartAt K p).symm) y‖ ^ 2)
      (fun y ↦ ‖Form.inChart (nativeScalarDifferential f).val p y‖ ^ 2) S := by
    intro y hy
    have he : Form.inChart (nativeScalarDifferential f).val p y =
        ContinuousAlternatingMap.ofSubsingleton ℝ K ℝ (0 : Fin 1)
          (fderiv ℝ (nativeZeroFormFunction f.val ∘ (chartAt K p).symm) y) := by
      ext v
      exact nativeScalarDifferential_chart_eval f p (hS hy) v
    change ‖fderiv ℝ (nativeZeroFormFunction f.val ∘ (chartAt K p).symm) y‖ ^ 2 =
      ‖Form.inChart (nativeScalarDifferential f).val p y‖ ^ 2
    rw [he,ContinuousAlternatingMap.norm_ofSubsingleton]
  rw [setIntegral_congr_fun hSc.measurableSet hN]
  exact h (nativeScalarDifferential f)

end LocalNorm


section LocalScalarCube
open Ch17NativeCubePoincare

/-- The closure of a genuine single coordinate cube in the Euclidean model. -/
def nativeScalarClosedCube (v : Fin 4 → ℝ) (r : ℝ) : Set K :=
  (WithLp.toLp 2) '' ordinaryShiftedClosedCube 4 v r

private theorem nativeScalarClosedCube_compact (v : Fin 4 → ℝ) (r : ℝ) :
    IsCompact (nativeScalarClosedCube v r) := by
  exact (isCompact_Icc : IsCompact (ordinaryShiftedClosedCube 4 v r)).image
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous

private theorem nativeScalarClosedCube_nonempty (v : Fin 4 → ℝ) {r : ℝ} (hr : 0 < r) :
    (nativeScalarClosedCube v r).Nonempty := by
  refine ⟨WithLp.toLp 2 v,v,?_,rfl⟩
  exact ⟨le_rfl,fun i => le_add_of_nonneg_right hr.le⟩

private theorem nativeScalarHalfCube_subset (v : Fin 4 → ℝ) (r : ℝ) :
    euclideanGridBox 4 1 v r ⊆ nativeScalarClosedCube v r := by
  unfold euclideanGridBox nativeScalarClosedCube
  rw [Nat.cast_one,one_mul]
  apply image_mono
  intro x hx
  have h := mem_univ_pi.mp hx
  exact ⟨fun i => (h i).1.le,fun i => (h i).2⟩

private theorem nativeScalarHalfCube_integral_closed (v : Fin 4 → ℝ) (r : ℝ) (F : K → ℝ) :
    (∫ y in euclideanGridBox 4 1 v r, F y) = ∫ y in nativeScalarClosedCube v r, F y := by
  unfold euclideanGridBox nativeScalarClosedCube
  rw [Nat.cast_one,one_mul,euclidean_toLp_setIntegral,euclidean_toLp_setIntegral,
    ordinaryHalfOpenCube_integral_eq_closed]

private theorem nativeScalarHalfCube_real_volume (v : Fin 4 → ℝ) {r : ℝ} (hr : 0 < r) :
    (volume : Measure K).real (euclideanGridBox 4 1 v r) = r^4 := by
  have h := euclidean_toLp_setIntegral 4 (ordinaryHalfOpenCube 4 v r) (fun _ => (1:ℝ))
  rw [setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at h
  unfold euclideanGridBox
  rw [Nat.cast_one,one_mul,h]
  let u : Fin 4 → ℝ := fun i => v i + r
  change (volume (univ.pi (fun i => Ioc (v i) (u i)))).toReal = _
  have hle : v ≤ u := fun i => le_add_of_nonneg_right hr.le
  rw [Real.volume_pi_Ioc_toReal hle]
  simp [u]

private theorem nativeScalarOneCell_eq_box (v : Fin 4 → ℝ) (r : ℝ) (k : Fin 4 → Fin 1) :
    euclideanGridCell 4 1 v r k = euclideanGridBox 4 1 v r := by
  unfold euclideanGridCell euclideanGridBox ordinaryGridCell
  simp only [Nat.cast_one,one_mul]
  congr 2
  funext i
  rw [show k i = 0 from Subsingleton.elim _ _]
  simp

/-- Extend the actual scalar chart pullback beyond any compact patch,
with equality on a neighborhood of every point of the patch. -/
theorem nativeScalarChart_exists_smooth_extension (f : Z) (p : M) {S : Set K}
    (hSc : IsCompact S) (hS : S ⊆ (chartAt K p).target) :
    ∃ F : K → ℝ, ContDiff ℝ ∞ F ∧ ∀ x ∈ S,
      F =ᶠ[𝓝 x] nativeZeroFormFunction f.val ∘ (chartAt K p).symm := by
  let e := chartAt K p
  let Ψ : K → ℝ := nativeZeroFormFunction f.val ∘ e.symm
  have hΨ : ContDiffOn ℝ ∞ Ψ e.target := by
    have h := (f.property p).continuousLinearMap_comp scalarZeroEvaluation
    exact h.congr (fun y _ => (scalarZeroEvaluation_chart f.val p y).symm)
  obtain ⟨χ,hχ0,hχ1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (I := 𝓘(ℝ,K)) (n := ⊤) e.open_target.isClosed_compl hSc.isClosed
    (disjoint_left.2 fun x hx hxs => hx (hS hxs))
  let F (x : K) := χ x * Ψ x
  have hχ : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.mp χ.contMDiff
  refine ⟨F,contDiff_iff_contDiffAt.mpr (fun x => ?_),fun x hx => ?_⟩
  · by_cases hx : x ∈ e.target
    · exact hχ.contDiffAt.mul ((hΨ x hx).contDiffAt (e.open_target.mem_nhds hx))
    · apply contDiffAt_const.congr_of_eventuallyEq
      have hzero : ∀ᶠ y in 𝓝 x, χ y = 0 :=
        Filter.Eventually.filter_mono (nhds_le_nhdsSet (show x ∈ e.targetᶜ from hx)) hχ0
      filter_upwards [hzero] with y hy
      change χ y * Ψ y = (0:ℝ)
      rw [hy,zero_mul]
  · have hone : ∀ᶠ y in 𝓝 x, χ y = 1 :=
      Filter.Eventually.filter_mono (nhds_le_nhdsSet hx) hχ1
    filter_upwards [hone] with y hy
    change χ y * Ψ y = Ψ y
    rw [hy,one_mul]

/-- The actual mean of the scalar chart function, in the single native
Lebesgue cube. Its volume is exactly the fourth power of the side length. -/
def nativeScalarChartCubeMean (f : Z) (p : M) (v : Fin 4 → ℝ) (r : ℝ) : ℝ :=
  (∫ y in euclideanGridBox 4 1 v r, nativeZeroFormFunction f.val ((chartAt K p).symm y)) / r^4

/-- Local scalar Poincaré on a genuine chart cube. The square error after
subtracting the actual Euclidean mean is controlled by the native global
Dirichlet norm, uniformly in the smooth scalar. -/
theorem nativeScalarChartCubePoincare (G : NativeScalarEnergyData M) (p : M)
    (v : Fin 4 → ℝ) {r : ℝ} (hr : 0 < r)
    (hS : nativeScalarClosedCube v r ⊆ (chartAt K p).target) :
    ∃ C > 0, ∀ f : Z, (∫ y in euclideanGridBox 4 1 v r,
      (nativeZeroFormFunction f.val ((chartAt K p).symm y) -
        nativeScalarChartCubeMean f p v r)^2) ≤ C * ‖nativeScalarGradient G f‖^2 := by
  let S := nativeScalarClosedCube v r
  let U := euclideanGridBox 4 1 v r
  have hSc : IsCompact S := nativeScalarClosedCube_compact v r
  have hU : U ⊆ S := nativeScalarHalfCube_subset v r
  have hUm : MeasurableSet U := euclideanGridBox_measurable 4 1 v r
  obtain ⟨a,ha,hE⟩ := nativeScalarChartDerivative_L2_sq_le_energy G p hSc
    (nativeScalarClosedCube_nonempty v hr) hS
  let Q : ℝ := ((2:ℝ)^4*4)*r^2
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  refine ⟨Q*a⁻¹,mul_pos hQ (inv_pos.2 ha),fun f => ?_⟩
  let Ψ : K → ℝ := nativeZeroFormFunction f.val ∘ (chartAt K p).symm
  obtain ⟨F,hF,hEq⟩ := nativeScalarChart_exists_smooth_extension f p hSc hS
  have hEq' : EqOn F Ψ U :=
    fun y hy => (hEq y (hU hy)).eq_of_nhds
  let m := nativeScalarChartCubeMean f p v r
  let F₀ (y : K) := F y - m
  have hf₀ : ContDiff ℝ 1 F₀ :=
    (hF.sub contDiff_const).of_le (by simp)
  have hm : m = (∫ y in U, F y) / r^4 := by
    change (∫ y in U, Ψ y) / r^4 = _
    rw [setIntegral_congr_fun hUm (fun y hy => (hEq' hy).symm)]
  have h0 : ∫ y in U, F₀ y = 0 := by
    change (∫ y in U, F y - m) = 0
    rw [integral_sub (euclideanGridBox_integrable 4 1 v r F hF.continuous)
          (euclideanGridBox_integrable 4 1 v r (fun _ => m) continuous_const),
      setIntegral_const,smul_eq_mul,nativeScalarHalfCube_real_volume v hr,hm]
    have hne : r^4 ≠ 0 := pow_ne_zero _ hr.ne'
    field_simp
    simp [U]
  have hGrid0 (k : Fin 4 → Fin 1) : ∫ y in euclideanGridCell 4 1 v r k, F₀ y = 0 := by
    rw [nativeScalarOneCell_eq_box]
    exact h0
  have hG := euclideanGrid_scalar_poincare_zero 4 1 v hr F₀ hf₀ hGrid0
  have hDiff : EqOn (fun y => ‖fderiv ℝ F₀ y‖^2) (fun y => ‖fderiv ℝ Ψ y‖^2) U := by
    intro y hy
    change ‖fderiv ℝ (fun z => F z - m) y‖^2 = _
    rw [fderiv_sub_const,(hEq y (hU hy)).fderiv_eq]
  have hValues : EqOn (fun y => (F₀ y)^2) (fun y => (Ψ y - m)^2) U := by
    intro y hy
    change (F y - m)^2 = (Ψ y - m)^2
    rw [hEq' hy]
  rw [setIntegral_congr_fun hUm hValues,setIntegral_congr_fun hUm hDiff,
    nativeScalarHalfCube_integral_closed v r (fun y => ‖fderiv ℝ Ψ y‖^2)] at hG
  change (∫ y in U, (Ψ y-m)^2) ≤ Q * (∫ y in S, ‖fderiv ℝ Ψ y‖^2) at hG
  have hscaled : (∫ y in S, ‖fderiv ℝ Ψ y‖^2) ≤ a⁻¹ * ‖nativeScalarGradient G f‖^2 := by
    have hh := mul_le_mul_of_nonneg_left (hE f) (inv_nonneg.mpr ha.le)
    rw [← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul] at hh
    exact hh
  exact hG.trans ((mul_le_mul_of_nonneg_left hscaled hQ.le).trans_eq (mul_assoc Q a⁻¹ _).symm)

end LocalScalarCube

end CannasHarness.Smooth.Ch17NativeScalarPoissonEnergy
