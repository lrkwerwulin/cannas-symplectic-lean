import CannasHarness.Chapter06NoncompactNormalSafeRadius

/-! The actual variable open disk of the orthogonal normal subspace,
the actual open target, the actual maps `(p,v) ↦ e(p)+v` and
`q ↦ (π(q),q-e(π(q)))`, and the nearest-point equation on their
entire domain. The ambient inclusion of the normal disk and both
ambient coordinate maps carry their real topologies. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section
open Set Filter Topology Function
open scoped ContDiff Manifold RealInnerProductSpace
namespace CannasHarness.Ch06NoncompactTrueNormalTube
open Ch06ClosedEuclideanProjection Ch06NoncompactNormalSafeRadius
  Chapter07ActualCompactNearestRetraction
variable {E F M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M]
  [ChartedSpace F M] [IsManifold 𝓘(ℝ,F) ∞ M]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
local notation "IF" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)

abbrev ActualOrthogonalNormal (e : M→E) :=
  {x : M×E // IsActualNormal (F:=F) e x.1 x.2}

def openNormalRadius (e : M→E) (ε : M→ℝ) :
    Set (ActualOrthogonalNormal (F:=F) e) :=
  {x | ‖x.val.2‖ < ε x.val.1}

abbrev ActualVariableNormalDisk (e : M→E) (ε : M→ℝ) :=
    openNormalRadius (F:=F) e ε

omit [IsManifold 𝓘(ℝ,F) ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem openNormalRadius_isOpen (e : M→E) (ε : M→ℝ) (hε : Continuous ε) :
    IsOpen (openNormalRadius (F:=F) e ε) :=
  isOpen_lt (continuous_snd.comp continuous_subtype_val).norm
    (hε.comp (continuous_fst.comp continuous_subtype_val))

def diskPoint {e : M→E} {ε : M→ℝ} (p : M) (v : E)
    (hn : IsActualNormal (F:=F) e p v) (hε : ‖v‖<ε p) :
    ActualVariableNormalDisk (F:=F) e ε :=
  ⟨⟨(p,v),hn⟩,hε⟩

def diskInclusion {e : M→E} {ε : M→ℝ} (x : ActualVariableNormalDisk (F:=F) e ε) : M×E :=
  x.val.val

omit [IsManifold 𝓘(ℝ,F) ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem continuous_diskInclusion {e : M→E} {ε : M→ℝ} :
    Continuous (diskInclusion (F:=F) (e:=e) (ε:=ε)) :=
  continuous_subtype_val.comp continuous_subtype_val

def literalNormalAddition (e : M→E) (ε : M→ℝ) (x : ActualVariableNormalDisk (F:=F) e ε) : E :=
  e (diskInclusion x).1 + (diskInclusion x).2

omit [IsManifold 𝓘(ℝ,F) ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem normal_scale {e : M→E} {p : M} {v : E}
    (hv : IsActualNormal (F:=F) e p v) (t : ℝ) :
    IsActualNormal (F:=F) e p (t • v) := by
  intro u
  rw [real_inner_smul_left,hv u,mul_zero]

structure VariableNormalTubeData (e : M→E) where
  basepoint : M
  radius : M → ℝ
  radius_continuous : Continuous radius
  radius_positive : ∀ p,0<radius p
  radius_decay : ∀ δ > (0:ℝ), ∃ R : ℝ, 0<R ∧ ∀ p,R≤‖e p‖ → radius p<δ
  U : TopologicalSpace.Opens E
  contains_base : range e ⊆ (U : Set E)
  π : E → M
  π_smooth : ContMDiffOn IE IF ∞ π (U : Set E)
  π_is_nearest : ∀ q∈(U : Set E),∀ x,IsNearest e q x ↔ x=π q
  target_iff_actual_nearest : ∀ q : E, q∈(U : Set E) ↔
    ∃ x, IsNearest e q x ∧ ‖q-e x‖<radius x
  equiv : ActualVariableNormalDisk (F:=F) e radius ≃ₜ U
  equiv_is_literal : ∀ x, (equiv x).val = literalNormalAddition e radius x
  inverse_is_literal : ∀ q : U, diskInclusion (equiv.symm q)=(π q.val,q.val-e (π q.val))
  inverse_ambient_smooth :
    ContMDiffOn IE (ModelWithCorners.prod IF IE) ∞ (fun q => (π q,q-e (π q))) (U : Set E)
  forward_ambient_smooth : ContMDiff (ModelWithCorners.prod IF IE) IE ∞ (fun x : M×E => e x.1+x.2)

theorem exists_decay_bound_for_true_variable_normal_tubes {e : M→E}
    (he : ContMDiff IF IE ∞ e) (hEmb : IsClosedEmbedding e)
    (hImm : ∀ p,Injective (mfderiv IF IE e p)) (p₀ : M) :
    ∃ ε₀ : M→ℝ, Continuous ε₀ ∧ (∀ p,0<ε₀ p) ∧
      (∀ δ > (0:ℝ), ∃ R : ℝ, 0<R ∧ ∀ p,R≤‖e p‖ → ε₀ p<δ) ∧
      ∀ ε : M→ℝ, Continuous ε → (∀ p,0<ε p) → (∀ p,ε p≤ε₀ p) →
        ∃ D : VariableNormalTubeData (F:=F) e, D.radius=ε := by
  let π := closedImageNearest hEmb.isClosed_range p₀
  obtain ⟨W,A,hW,hWb,hπ,hnear,hA,hAZ,hSafe⟩ :=
    exists_noncompact_normal_pair_domain he hEmb hImm p₀
  obtain ⟨ε₀,hε₀c,hε₀pos,hε₀dec,hε₀safe⟩ :=
    positive_varying_radius_in_actual_pair_domain he.continuous hA hAZ
  refine ⟨ε₀,hε₀c,hε₀pos,hε₀dec,?_⟩
  intro ε hε hεpos hεle
  have hεdec (δ : ℝ) (hδ : 0<δ) : ∃ R : ℝ, 0<R ∧ ∀ p,R≤‖e p‖ → ε p<δ := by
    obtain ⟨R,hR,h⟩ := hε₀dec δ hδ
    exact ⟨R,hR,fun p hp => (hεle p).trans_lt (h p hp)⟩
  have hεsafe (p : M) (v : E) (hv : ‖v‖<ε p) : (e p,v)∈A :=
    hε₀safe p v (hv.trans_le (hεle p))
  let R : E→ℝ := fun q => ε (π q) - ‖q-e (π q)‖
  let U₀ : Set E := W ∩ R ⁻¹' Ioi 0
  have hδ : ContinuousOn R W :=
    (hε.comp_continuousOn hπ.continuousOn).sub
      ((continuous_id.continuousOn.sub (he.continuous.comp_continuousOn hπ.continuousOn)).norm)
  have hU₀ : IsOpen U₀ := hδ.isOpen_inter_preimage hW isOpen_Ioi
  let U : TopologicalSpace.Opens E := ⟨U₀,hU₀⟩
  have hπbase (p : M) : π (e p)=p :=
    genuine_nearest_on_image hEmb.injective p _ (closedImageNearest_isNearest hEmb.isClosed_range p₀ (e p))
  have hUb : range e ⊆ U₀ := by
    rintro _ ⟨p,rfl⟩
    refine ⟨hWb (mem_range_self p),?_⟩
    change 0<ε (π (e p)) - ‖e p-e (π (e p))‖
    rw [hπbase,sub_self,norm_zero,sub_zero]
    exact hεpos p
  let T := ActualVariableNormalDisk (F:=F) e ε
  have hnorm (x : T) : IsActualNormal (F:=F) e (diskInclusion x).1 (diskInclusion x).2 :=
    x.val.property
  have hshort (x : T) : ‖(diskInclusion x).2‖<ε (diskInclusion x).1 := x.property
  have hin (x : T) : literalNormalAddition e ε x ∈ W ∧
      π (literalNormalAddition e ε x)=(diskInclusion x).1 :=
    hSafe (diskInclusion x).1 (diskInclusion x).2
      (hεsafe _ _ (hshort x)) (hnorm x)
  have hfU (x : T) : literalNormalAddition e ε x ∈ U₀ := by
    refine ⟨(hin x).1,?_⟩
    change 0<ε (π (literalNormalAddition e ε x)) -
      ‖literalNormalAddition e ε x - e (π (literalNormalAddition e ε x))‖
    rw [(hin x).2]
    change 0<ε (diskInclusion x).1 -
      ‖e (diskInclusion x).1 + (diskInclusion x).2 - e (diskInclusion x).1‖
    rw [add_sub_cancel_left]
    exact sub_pos.mpr (hshort x)
  let f : T→U := fun x => ⟨literalNormalAddition e ε x,hfU x⟩
  let qInv : E→M×E := fun q => (π q,q-e (π q))
  have hInvN (q : U) : IsActualNormal (F:=F) e (qInv q.val).1 (qInv q.val).2 :=
    actual_nearest_is_orthogonal he (closedImageNearest_isNearest hEmb.isClosed_range p₀ q.val)
  have hInvR (q : U) : ‖(qInv q.val).2‖<ε (qInv q.val).1 := sub_pos.mp q.property.2
  let inv : U→T := fun q => diskPoint (qInv q.val).1 (qInv q.val).2 (hInvN q) (hInvR q)
  have hf : Continuous f :=
    ((he.continuous.comp (continuous_fst.comp continuous_diskInclusion)).add
      (continuous_snd.comp continuous_diskInclusion)).subtype_mk hfU
  have hπU : Continuous (fun q : U => π q.val) :=
    continuousOn_iff_continuous_restrict.mp (hπ.continuousOn.mono inter_subset_left)
  have hi : Continuous inv := by
    have h : Continuous (fun q : U => qInv q.val) :=
      hπU.prodMk (continuous_subtype_val.sub (he.continuous.comp hπU))
    exact (h.subtype_mk hInvN).subtype_mk hInvR
  let D : T≃ₜU :=
    { toFun := f
      invFun := inv
      left_inv := by
        intro x
        apply Subtype.ext
        apply Subtype.ext
        change qInv (literalNormalAddition e ε x) = diskInclusion x
        change (π (literalNormalAddition e ε x),literalNormalAddition e ε x -
          e (π (literalNormalAddition e ε x)))=diskInclusion x
        rw [(hin x).2]
        exact Prod.ext rfl (add_sub_cancel_left _ _)
      right_inv := by
        intro q
        apply Subtype.ext
        change e (π q.val) + (q.val-e (π q.val))=q.val
        abel
      continuous_toFun := hf
      continuous_invFun := hi }
  have hInvSmooth : ContMDiffOn IE (ModelWithCorners.prod IF IE) ∞ qInv U₀ := by
    have hR : ContMDiffOn IE IE ∞ (fun q => q-e (π q)) W :=
      contMDiffOn_iff_contDiffOn.mpr
        (contDiff_id.contDiffOn.sub (contMDiffOn_iff_contDiffOn.mp (he.comp_contMDiffOn hπ)))
    exact (hπ.prodMk hR).mono inter_subset_left
  have hF : ContMDiff (ModelWithCorners.prod IF IE) IE ∞ (fun x : M×E => e x.1+x.2) := by
    have ha : ContMDiff (ModelWithCorners.prod IE IE) IE ∞ (fun x : E×E=>x.1+x.2) :=
      by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact contDiff_add.contMDiff
    exact ha.comp ((he.comp contMDiff_fst).prodMk contMDiff_snd)
  refine ⟨⟨p₀,ε,hε,hεpos,hεdec,U,hUb,π,hπ.mono inter_subset_left,?_,?_,D,
    fun _=>rfl,fun _=>rfl,hInvSmooth,hF⟩,rfl⟩
  · intro q hq x
    exact ⟨hnear q hq.1 x,fun hx=>hx.symm ▸ closedImageNearest_isNearest hEmb.isClosed_range p₀ q⟩
  · intro q
    constructor
    · intro hq
      exact ⟨π q,closedImageNearest_isNearest hEmb.isClosed_range p₀ q,sub_pos.mp hq.2⟩
    · rintro ⟨x,hx,hshortx⟩
      have hn := actual_nearest_is_orthogonal he hx
      have hs := hSafe x (q-e x) (hεsafe x _ hshortx) hn
      have hh : e x+(q-e x)=q := by abel
      rw [hh] at hs
      refine ⟨hs.1,?_⟩
      change 0<ε (π q)-‖q-e (π q)‖
      have hpEq : π q=x := hs.2
      rw [hpEq]
      exact sub_pos.mpr hshortx

theorem exists_noncompact_true_variable_normal_tube {e : M→E}
    (he : ContMDiff IF IE ∞ e) (hEmb : IsClosedEmbedding e)
    (hImm : ∀ p,Injective (mfderiv IF IE e p)) (p₀ : M) :
    Nonempty (VariableNormalTubeData (F:=F) e) := by
  obtain ⟨ε,hc,hp,_,h⟩ := exists_decay_bound_for_true_variable_normal_tubes he hEmb hImm p₀
  obtain ⟨D,_⟩ := h ε hc hp (fun _=>le_rfl)
  exact ⟨D⟩

#print axioms openNormalRadius_isOpen
#print axioms exists_decay_bound_for_true_variable_normal_tubes
#print axioms exists_noncompact_true_variable_normal_tube
end CannasHarness.Ch06NoncompactTrueNormalTube
