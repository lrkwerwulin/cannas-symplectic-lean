import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Connected.Clopen

open Set Filter Bundle
open scoped Manifold Topology ContDiff

namespace CannasHarness.NativeDelzant

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]

/-- A locally trivial tangent bundle over a Hausdorff base is Hausdorff. -/
theorem tangent_totalSpace_t2 : T2Space (TangentBundle I M) := by
  constructor
  intro a b hab
  let p := (π E (TangentSpace I) : TangentBundle I M → M)
  by_cases he : p a = p b
  · let e := (trivializationAt E (TangentSpace I) (p a)).toOpenPartialHomeomorph
    have ha : a ∈ e.source := (Trivialization.mem_source _).2
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (p a))
    have hb : b ∈ e.source := by
      change b ∈ (trivializationAt E (TangentSpace I) (p a)).source
      exact (Trivialization.mem_source _).2 (he ▸
        FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (p a))
    have hn : e a ≠ e b := fun hh => hab (e.injOn ha hb hh)
    obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ := t2_separation hn
    refine ⟨e.source ∩ e ⁻¹' u, e.source ∩ e ⁻¹' v,
      e.isOpen_inter_preimage hu, e.isOpen_inter_preimage hv, ⟨ha, hau⟩, ⟨hb, hbv⟩, ?_⟩
    exact Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp huv hx.2 hy.2
  · obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ := t2_separation he
    have hp : Continuous p := FiberBundle.continuous_proj E (TangentSpace I)
    exact ⟨p ⁻¹' u, p ⁻¹' v, hp.isOpen_preimage _ hu, hp.isOpen_preimage _ hv, hau, hbv,
      Set.disjoint_left.mpr (fun _ hx hy => Set.disjoint_left.mp huv hx hy)⟩

/-- The actual tangent-map equalizer does not acquire new base points at a
boundary of a region of local identity. -/
theorem tangent_fixed_over_closure_of_local_identity {f : M → M}
    (hf : ContMDiff I I 1 f) {x : M}
    (hx : x ∈ closure {y : M | f =ᶠ[𝓝 y] id})
    (v : TangentSpace I x) :
    tangentMap I I f (⟨x, v⟩ : TangentBundle I M) = ⟨x, v⟩ := by
  let s : Set M := {y | f =ᶠ[𝓝 y] id}
  let p := (π E (TangentSpace I) : TangentBundle I M → M)
  let F := tangentMap I I f
  letI : T2Space (TangentBundle I M) := tangent_totalSpace_t2 (I := I)
  have hc : IsClosed {z : TangentBundle I M | F z = z} :=
    isClosed_eq (hf.continuous_tangentMap le_rfl) continuous_id
  have hs : p ⁻¹' s ⊆ {z : TangentBundle I M | F z = z} := by
    intro z hz
    rcases z with ⟨y, w⟩
    have hy : f =ᶠ[𝓝 y] id := hz
    have he := hy.eq_of_nhds
    change f y = y at he
    change tangentMap I I f ⟨y, w⟩ = ⟨y, w⟩
    have hder := hy.mfderiv_eq (I := I) (I' := I)
    calc
      tangentMap I I f ⟨y, w⟩ =
          tangentMap I I id (⟨y, w⟩ : TangentBundle I M) := by
        change (⟨f y, mfderiv I I f y w⟩ : TangentBundle I M) =
          ⟨y, mfderiv I I id y w⟩
        rw [hder]
        congr
      _ = _ := by simp only [tangentMap_id, id_eq]
  have hpre : (⟨x, v⟩ : TangentBundle I M) ∈ p ⁻¹' closure s := hx
  exact closure_minimal hs hc
    ((FiberBundle.isOpenMap_proj (F := E) (E := TangentSpace I)).preimage_closure_subset_closure_preimage hpre)

/-- Local linearization at fixed points is the only remaining input in this
connected-manifold propagation lemma. The hypothesis uses the true bundled
derivative, not an abstract surrogate for it. -/
theorem eq_id_of_tangent_fixed_at_point [PreconnectedSpace M] {f : M → M}
    (hf : ContMDiff I I 1 f)
    (local_identity : ∀ y : M,
      (∀ v : TangentSpace I y,
        tangentMap I I f (⟨y, v⟩ : TangentBundle I M) = ⟨y, v⟩) →
      f =ᶠ[𝓝 y] id)
    {x : M} (hx : ∀ v : TangentSpace I x,
      tangentMap I I f (⟨x, v⟩ : TangentBundle I M) = ⟨x, v⟩) :
    f = id := by
  let s : Set M := {y | f =ᶠ[𝓝 y] id}
  have ho : IsOpen s := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact eventually_eventually_nhds.mpr hy
  have hc : IsClosed s := closure_subset_iff_isClosed.mp (fun y hy =>
    local_identity y (fun v => tangent_fixed_over_closure_of_local_identity hf hy v))
  have hu : s = univ := (show IsClopen s from ⟨hc, ho⟩).eq_univ ⟨x, local_identity x hx⟩
  funext y
  have hy : y ∈ s := hu ▸ mem_univ y
  exact (show f =ᶠ[𝓝 y] id from hy).eq_of_nhds

omit [T2Space M] [IsManifold I 1 M] in
/-- An injective local chart intertwining the action with the honest bundled
derivative makes a tangent-trivial map equal to the identity near that point. -/
theorem eventuallyEq_id_of_local_tangent_conjugacy {f : M → M} {y : M}
    (e : OpenPartialHomeomorph M (TangentSpace I y)) (hy : y ∈ e.source)
    (local_conjugacy : ∀ᶠ z in 𝓝 y, f z ∈ e.source ∧
      tangentMap I I f (⟨y, e z⟩ : TangentBundle I M) = ⟨y, e (f z)⟩)
    (hfixed : ∀ v : TangentSpace I y,
      tangentMap I I f (⟨y, v⟩ : TangentBundle I M) = ⟨y, v⟩) :
    f =ᶠ[𝓝 y] id := by
  filter_upwards [local_conjugacy, e.open_source.mem_nhds hy] with z hz hzs
  have hv : (⟨y, e (f z)⟩ : TangentBundle I M) = ⟨y, e z⟩ :=
    hz.2.symm.trans (hfixed (e z))
  change f z = z
  exact e.injOn hz.1 hzs (Bundle.TotalSpace.mk_inj.mp hv)

/-- For an effective smooth action, a group element whose tangent action
is trivial at one fixed point is the identity, provided its germ admits
the local tangent conjugacy at the required fixed points. -/
theorem eq_one_of_trivial_fixed_point_tangent_action [PreconnectedSpace M]
    {G : Type*} [Group G] [MulAction G M] [FaithfulSMul G M]
    (g : G) (hs : ContMDiff I I 1 (fun z : M => g • z))
    (linearizes : ∀ y : M, g • y = y →
      ∃ e : OpenPartialHomeomorph M (TangentSpace I y), y ∈ e.source ∧
        ∀ᶠ z in 𝓝 y, g • z ∈ e.source ∧
          tangentMap I I (fun w : M => g • w) (⟨y, e z⟩ : TangentBundle I M) =
            ⟨y, e (g • z)⟩)
    {x : M} (hx : ∀ v : TangentSpace I x,
      tangentMap I I (fun z : M => g • z) (⟨x, v⟩ : TangentBundle I M) = ⟨x, v⟩) :
    g = 1 := by
  have h : (fun z : M => g • z) = id := eq_id_of_tangent_fixed_at_point hs
    (fun y hy => by
      have he : g • y = y := congrArg Bundle.TotalSpace.proj (hy 0)
      obtain ⟨e, hye, hl⟩ := linearizes y he
      exact eventuallyEq_id_of_local_tangent_conjugacy e hye hl hy) hx
  exact eq_of_smul_eq_smul (fun z : M => (congrFun h z).trans (one_smul G z).symm)

end CannasHarness.NativeDelzant
