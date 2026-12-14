import CannasHarness.HW23NativeHigherExteriorChart

/-! Local smooth generators in the original germ algebra yield genuine
smooth native alternating forms in every degree in actual charts. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4300000
noncomputable section
open ExteriorAlgebra Set Topology Filter
open scoped BigOperators Manifold ContDiff
namespace CannasHarness.HW23

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

def chartExteriorAlg (x : M) (q : E) : Sections IM M →ₐ[ℝ] EA (Module.Dual ℝ E) :=
  let a := (extChartAt IM x).symm
  (ExteriorAlgebra.map (mfderiv IM IM a q).toLinearMap.dualMap).comp
    (Pi.evalAlgHom ℝ (fun p : M => EA (Module.Dual ℝ (TangentSpace IM p))) (a q))

omit [FiniteDimensional ℝ E] [IsManifold IM ∞ M] in
theorem chartExteriorAlg_apply (x : M) (q : E) (s : Sections IM M) :
    chartExteriorAlg M x q s = chartExterior M x s q := rfl

structure FiniteSmoothExteriorChartExpression (x p : M) (s : Sections IM M) where
  indices : Type
  [finite : Fintype indices]
  U : Set E
  hU : IsOpen U
  hp : extChartAt IM x p ∈ U
  a : indices → EA (Module.Dual ℝ E)
  c : indices → E → ℝ
  smooth : ∀ i, ContDiffOn ℝ ∞ (c i) U
  eqOn : ∀ q ∈ U, chartExterior M x s q = ∑ i, c i q • a i

def chartOriginalGermOpen (x : M) (U : Set M) : Set E :=
  (extChartAt IM x).target ∩ (extChartAt IM x).symm ⁻¹' U

omit [FiniteDimensional ℝ E] [IsManifold IM ∞ M] in
theorem chartOriginalGermOpen_open (x : M) {U : Set M} (hU : IsOpen U) :
    IsOpen (chartOriginalGermOpen (E := E) M x U) :=
  (continuousOn_extChartAt_symm (I := IM) x).isOpen_inter_preimage
    (standardExtChartTarget_open M x) hU

omit [FiniteDimensional ℝ E] [IsManifold IM ∞ M] in
theorem chartOriginalGermOpen_mem (x p : M) {U : Set M}
    (hx : p ∈ (extChartAt IM x).source) (hp : p ∈ U) :
    extChartAt IM x p ∈ chartOriginalGermOpen (E := E) M x U :=
  ⟨(extChartAt IM x).map_source hx, by simpa only [mem_preimage,(extChartAt IM x).left_inv hx] using hp⟩

def chartRawCovectorEval (x : M)
    (w : (p : M) → Module.Dual ℝ (TangentSpace IM p)) (v q : E) : ℝ :=
  w ((extChartAt IM x).symm q) (mfderiv IM IM (extChartAt IM x).symm q v)

omit [FiniteDimensional ℝ E] in
theorem chartRawCovectorEval_smooth (x : M)
    (w : (p : M) → Module.Dual ℝ (TangentSpace IM p)) {U : Set M}
    (hw : ContMDiffOn (IM).tangent IR ∞ (fun p : TangentBundle IM M => w p.1 p.2)
      {v | v.1 ∈ U}) (v : E) :
    ContDiffOn ℝ ∞ (chartRawCovectorEval M x w v) (chartOriginalGermOpen (E := E) M x U) := by
  let c := (extChartAt IM x).symm
  let T := (extChartAt IM x).target
  let S := chartOriginalGermOpen (E := E) M x U
  have hc : ContMDiffOn IM IM ∞ c T := contMDiffOn_extChartAt_symm x
  have hd := hc.contMDiffOn_tangentMapWithin (m := ∞)
    (by simp) ((uniqueDiffOn_extChartAt_target x).uniqueMDiffOn)
  have hV : ContMDiffOn IM (IM).tangent ∞
      (tangentMapWithin IM IM c T ∘ constantModelVector v) S :=
    (hd.comp (constantModelVector_smooth v).contMDiffOn (fun _ hq => hq)).mono inter_subset_left
  have hMaps : MapsTo (tangentMapWithin IM IM c T ∘ constantModelVector v) S
      {y : TangentBundle IM M | y.1 ∈ U} := fun _ hq => hq.2
  refine (hw.comp hV hMaps).contDiffOn.congr (fun q hq => ?_)
  change w (c q) (mfderiv IM IM c q v) = w (c q) (mfderivWithin IM IM c T q v)
  rw [mfderivWithin_of_mem_nhds ((standardExtChartTarget_open M x).mem_nhds hq.1)]

def constantExteriorChartExpression (x p : M) (r : ℝ) :
    FiniteSmoothExteriorChartExpression M x p (algebraMap ℝ (Sections IM M) r) where
  indices := Unit
  finite := inferInstance
  U := univ
  hU := isOpen_univ
  hp := by simp
  a := fun _ => algebraMap ℝ _ r
  c := fun _ _ => 1
  smooth := fun _ => contDiffOn_const
  eqOn := fun q _ => by rw [← chartExteriorAlg_apply, AlgHom.commutes]; simp

def finiteExteriorChartExpression_add (x p : M) {s t : Sections IM M}
    (A : FiniteSmoothExteriorChartExpression M x p s)
    (B : FiniteSmoothExteriorChartExpression M x p t) :
    FiniteSmoothExteriorChartExpression M x p (s+t) := by
  letI := A.finite
  letI := B.finite
  refine ⟨A.indices ⊕ B.indices, A.U ∩ B.U,A.hU.inter B.hU,
    ⟨A.hp,B.hp⟩, Sum.elim A.a B.a, Sum.elim A.c B.c, ?_,?_⟩
  · intro i
    cases i with
    | inl i => exact (A.smooth i).mono inter_subset_left
    | inr i => exact (B.smooth i).mono inter_subset_right
  · intro q hq
    rw [← chartExteriorAlg_apply,map_add,chartExteriorAlg_apply,chartExteriorAlg_apply,
      A.eqOn q hq.1,B.eqOn q hq.2,Fintype.sum_sum_type]
    rfl

def finiteExteriorChartExpression_mul (x p : M) {s t : Sections IM M}
    (A : FiniteSmoothExteriorChartExpression M x p s)
    (B : FiniteSmoothExteriorChartExpression M x p t) :
    FiniteSmoothExteriorChartExpression M x p (s*t) := by
  letI := A.finite
  letI := B.finite
  refine ⟨A.indices × B.indices, A.U ∩ B.U,A.hU.inter B.hU,
    ⟨A.hp,B.hp⟩, fun i => A.a i.1 * B.a i.2, fun i q => A.c i.1 q * B.c i.2 q, ?_,?_⟩
  · exact fun i => ((A.smooth i.1).mono inter_subset_left).mul ((B.smooth i.2).mono inter_subset_right)
  · intro q hq
    rw [← chartExteriorAlg_apply,map_mul,chartExteriorAlg_apply,chartExteriorAlg_apply,
      A.eqOn q hq.1,B.eqOn q hq.2,Fintype.sum_prod_type,Finset.sum_mul]
    simp only [Finset.mul_sum,smul_mul_smul_comm]

theorem finiteExteriorChartExpression_exists (x p : M) (hx : p ∈ (extChartAt IM x).source)
    (s : Sections IM M) (hs : s ∈ germAlgebra IM M p) :
    Nonempty (FiniteSmoothExteriorChartExpression M x p s) := by
  unfold germAlgebra at hs
  induction hs using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with hz | hf | hw
    · obtain ⟨V,hV,hg⟩ := hz
      obtain ⟨U,hUV,hU,hp⟩ := mem_nhds_iff.mp hV
      refine ⟨⟨Unit,chartOriginalGermOpen (E := E) M x U,
        chartOriginalGermOpen_open (E := E) M x hU,chartOriginalGermOpen_mem M x p hx hp,
        fun _ => 0,fun _ _ => 0,fun _ => contDiffOn_const,?_⟩⟩
      intro q hq
      let a := (extChartAt IM x).symm
      let A : E →ₗ[ℝ] E := (show E →L[ℝ] E from mfderiv IM IM a q).toLinearMap
      let G : EA (Module.Dual ℝ E) := g (a q)
      change ExteriorAlgebra.map A.dualMap G = _
      have hg0 : G = (0 : EA (Module.Dual ℝ E)) := hg _ (hUV hq.2)
      rw [hg0,map_zero]
      simp
    · obtain ⟨f,V,hV,hf,rfl⟩ := hf
      obtain ⟨U,hUV,hU,hp⟩ := mem_nhds_iff.mp hV
      refine ⟨⟨Unit,chartOriginalGermOpen (E := E) M x U,
        chartOriginalGermOpen_open (E := E) M x hU,chartOriginalGermOpen_mem M x p hx hp,
        fun _ => 1,fun _ q => f ((extChartAt IM x).symm q),fun _ => ?_,?_⟩⟩
      · have hC : ContMDiffOn IM IM ∞ (extChartAt IM x).symm (extChartAt IM x).target :=
          contMDiffOn_extChartAt_symm x
        exact ((hf.mono hUV).comp (hC.mono inter_subset_left) (fun _ hy => hy.2)).contDiffOn
      · intro q _
        let a := (extChartAt IM x).symm
        let A : E →ₗ[ℝ] E := (show E →L[ℝ] E from mfderiv IM IM a q).toLinearMap
        change ExteriorAlgebra.map A.dualMap (algebraMap ℝ _ (f (a q))) = _
        rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one]
        simp only [Fintype.sum_unique]; rfl
    · obtain ⟨w,V,hV,hw,rfl⟩ := hw
      obtain ⟨U,hUV,hU,hp⟩ := mem_nhds_iff.mp hV
      refine ⟨⟨Fin (Module.finrank ℝ E),chartOriginalGermOpen (E := E) M x U,
        chartOriginalGermOpen_open (E := E) M x hU,chartOriginalGermOpen_mem M x p hx hp,
        fun i => ι ℝ (modelCoframe i : E →L[ℝ] ℝ).toLinearMap,
        fun i => chartRawCovectorEval M x w (modelFrame i),fun i => ?_,?_⟩⟩
      · exact chartRawCovectorEval_smooth M x w (hw.mono (fun _ ht => hUV ht)) _
      · intro q _
        let a := (extChartAt IM x).symm
        let A : E →ₗ[ℝ] E := (show E →L[ℝ] E from mfderiv IM IM a q).toLinearMap
        let W : Module.Dual ℝ E := (w (a q)).comp A
        change ExteriorAlgebra.map A.dualMap (ι ℝ (w (a q))) =
          ∑ i, W (modelFrame i) • ι ℝ (modelCoframe i : E →L[ℝ] ℝ).toLinearMap
        rw [ExteriorAlgebra.map_apply_ι]
        change ι ℝ W = _
        simp_rw [← map_smul]
        rw [← map_sum,coframe_reconstruct modelFrame modelCoframe modelCoframe_resolution]
  | algebraMap r => exact ⟨constantExteriorChartExpression M x p r⟩
  | add a b _ _ ha hb =>
    obtain ⟨A⟩ := ha; obtain ⟨B⟩ := hb
    exact ⟨finiteExteriorChartExpression_add M x p A B⟩
  | mul a b _ _ ha hb =>
    obtain ⟨A⟩ := ha; obtain ⟨B⟩ := hb
    exact ⟨finiteExteriorChartExpression_mul M x p A B⟩

theorem chartNativeAlternating_smoothAt_of_germ (n : ℕ) (x p : M)
    (hx : p ∈ (extChartAt IM x).source) (s : Sections IM M) (hs : s ∈ germAlgebra IM M p) :
    ContDiffAt ℝ ∞ (chartNativeAlternating M n x s) (extChartAt IM x p) := by
  obtain ⟨d⟩ := finiteExteriorChartExpression_exists M x p hx s hs
  letI := d.finite
  apply ContDiffOn.contDiffAt (s := d.U) _ (d.hU.mem_nhds d.hp)
  have hy : ContDiffOn ℝ ∞
      (fun q => ∑ i, d.c i q • exteriorTupleContinuous n (d.a i)) d.U :=
    ContDiffOn.sum (s := Finset.univ) (fun i _ => (d.smooth i).smul_const _)
  refine hy.congr (fun q hq => ?_)
  simp only [chartNativeAlternating,d.eqOn q hq,map_sum,map_smul]

#print axioms chartExteriorAlg_apply
#print axioms chartOriginalGermOpen_open
#print axioms chartOriginalGermOpen_mem
#print axioms chartRawCovectorEval_smooth
#print axioms finiteExteriorChartExpression_exists
#print axioms chartNativeAlternating_smoothAt_of_germ

end CannasHarness.HW23
