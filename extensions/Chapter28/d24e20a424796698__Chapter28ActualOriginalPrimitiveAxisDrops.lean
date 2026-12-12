import CannasHarness.Chapter28ActualPrimitiveCommonEqualityChart

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Filter Topology Module Matrix BigOperators
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalPrimitiveAxisDrops
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOriginalIntegralSliceCharacterBasis
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualPrimitiveCircleAmbientJet
open CannasHarness.Chapter28ActualMarkedCircleMomentHessian
open CannasHarness.Chapter28ActualPrimitiveCircleWeightRate
open CannasHarness.Chapter28ActualOriginalWeightComplementFixed
open CannasHarness.Chapter28ActualPrimitiveMovingPlane
open CannasHarness.Chapter28ActualOriginalPrimitiveLocalMaximum
open CannasHarness.Chapter28ActualPrimitiveCommonEqualityChart

variable {I J K N E M:Type} [Fintype I] [Fintype K] [DecidableEq I] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "T" => (I→Circle)
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iʀ" => 𝓘(ℝ,ℝ)
local notation U "ᵒ[" B "]" => Submodule.orthogonalBilin B U
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

/-- The actual original moment can independently decrease along
each positive primitive weight coordinate without changing the
other primitive components. The witnesses are on actual images of
one normalized original chart, not points of a proposed model cone. -/
theorem actualOriginalPrimitiveAxisDrops_andLocalMax
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (W:Submodule ℝ E) (Q:↥(ψ.stabilizer p)→*(W≃L[ℝ]W)) (P:NativeCompatibleHermitianData W)
    {φ:K→↥(ψ.stabilizer p)→ₜ*Circle} {A:Matrix K I ℤ}
    (L:ActualIntegralSliceCharacterBasis χ φ A)
    (hSplit:let U := (mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1:Dɢ→L[ℝ]E).toLinearMap.range
      U⊔W=Uᵒ[actualNativeOrbitBilinear Ω.form p])
    (hB:P.B=(actualNativeOrbitBilinear Ω.form p).restrict W)
    (hQ:∀(h:ψ.stabilizer p)(w:W),(Q h w).val=(mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) w.val) :
    letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
    ∀ (b:Basis K ℂ W),
      (∀(k:K)(h:ψ.stabilizer p),Q h (b k)=(L.fullPhase h k:ℂ) • b k) →
      let m (k:K) (q:M) := μ q (actualMarkedAmbientCircleVelocity C (L.primitive k))
      (∀k:K,IsLocalMax (m k) p) ∧
      ∀k:K,∃q:M,m k q<m k p ∧ ∀j:K,j≠k→m j q=m j p := by
  letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
  intro b hb
  let B := actualNativeOrbitBilinear Ω.form p
  let Z := Wᵒ[B]
  obtain ⟨hCW,_hFix,hZ⟩ := actualOriginalSameWeightComplement_fixes ψ p C χ hMark Ω hψ W P
    hSplit hB (fun h w↦(hQ h w) ▸ (Q h w).property)
  obtain ⟨e,hp,hc,hBase,hJet,hChart,_hess⟩ :=
    exists_actualOriginalMarkedCircleMomentHessian ψ p C χ hMark Ω μ hμ
  have h0 : (0:E)∈e.target := hc ▸ e.map_source hp
  have hRates := actualMarkedPrimitiveCircleLinearization_weight_lines ψ p C χ hMark W Q P L hQ b hb
  let m (k:K) (q:M) := μ q (actualMarkedAmbientCircleVelocity C (L.primitive k))
  let π : E→ₗ[ℝ]W := W.projectionOnto Z hCW
  have hOne (k:K) : ∃ (A₁:ℂ→L[ℝ]E)(S:Set E),IsOpen S ∧ (0:E)∈S ∧ S⊆e.target ∧
      (∀z:ℂ,A₁ z=(z • b k:W).val) ∧
      ∀y∈S,m k (e.symm y)≤m k p ∧ (m k (e.symm y)=m k p↔b.repr (π y) k=0) := by
    let z := L.primitive k
    let Y := actualMarkedCircleLinearization ψ p C χ hMark z
    let f := fun y:E↦m k (e.symm y)
    obtain ⟨c,A₁,hA,hCA,hY⟩ :=
      exists_actualPrimitiveMovingPlane W Z hCW P Y (hZ z) b k (hRates k).1 (hRates k).2
    have hCoord : ∀x:E,c x=b.repr (π x) k :=
      actualPrimitiveCoordinate_eq_sliceProjection W Z hCW P Y c A₁ hCA hY (hZ z) b k hA (hRates k).2
    have hPos : 0<Form.eval₂ Ω.form p (A₁ 1) (A₁ Complex.I) := by
      rw [hA,hA,one_smul,nativeJComplex_I_smul,←actualNativeOrbitBilinear_eval]
      change 0<(B.restrict W) (b k) (P.J (b k))
      rw [←hB]
      exact P.compatible_positive (b k) (b.ne_zero k)
    have hS : ContMDiff Iₘ Iʀ ∞ (m k) := hμ.smooth.clm_apply contMDiff_const
    have hF : ContDiffOn ℝ ∞ f e.target := (hS.comp_contMDiffOn e.contMDiffOn_invFun).contDiffOn
    have hDf (y:E) (hy:y∈e.target) : DifferentiableAt ℝ f y :=
      (hF.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
    have hE (y:E) (hy:y∈e.target) (w:E) : fderiv ℝ f y w=
        (Form.pullback (E:=E) e.symm Ω.form y) ![(2*Real.pi) • A₁ (Complex.I*c y),w] := by
      have hh := hChart z y hy w
      change fderiv ℝ f y w=(Form.pullback (E:=E) e.symm Ω.form y) ![Y y,w] at hh
      rwa [hY] at hh
    obtain ⟨S,hSo,hS0,hSt,hSm⟩ :=
      actualPolarPlaneHeight_local_neighborhood Ω e h0 p hBase hJet f hDf c A₁ hCA hPos hE
    refine ⟨A₁,S,hSo,hS0,hSt,hA,?_⟩
    intro y hy
    have h := hSm y hy
    change m k (e.symm y)≤m k (e.symm 0) ∧ (m k (e.symm y)=m k (e.symm 0)↔c y=0) at h
    rwa [hBase,hCoord] at h
  classical
  choose V S hSo hS0 _hSt hA hRead using hOne
  refine ⟨?_,?_⟩
  · intro k
    let U := e.source∩e ⁻¹' S k
    have hU : IsOpen U := e.toOpenPartialHomeomorph.isOpen_inter_preimage (hSo k)
    have hU0 : p∈U := by
      refine ⟨hp,?_⟩
      change e p∈S k
      rw [hc]
      exact hS0 k
    change ∀ᶠ q in 𝓝 p,m k q≤m k p
    filter_upwards [hU.mem_nhds hU0] with q hq
    exact (le_of_eq (congrArg (m k) (e.left_inv hq.1)).symm).trans (hRead k (e q) hq.2).1
  · intro k
    let f : ℝ→E := fun t↦V k (t:ℂ)
    let U := ⋂ j:K,S j
    have hU : IsOpen U := isOpen_iInter_of_finite hSo
    have h0U : (0:E)∈U := mem_iInter.mpr hS0
    have hf : Continuous f := (V k).continuous.comp Complex.continuous_ofReal
    have hf0 : f 0=0 := by change V k ((0:ℝ):ℂ)=0; rw [Complex.ofReal_zero,map_zero]
    obtain ⟨δ,hδ,hδU⟩ := Metric.isOpen_iff.mp (hU.preimage hf) 0
      (show f 0∈U from hf0.symm ▸ h0U)
    let t := δ/2
    have ht : 0<t := half_pos hδ
    have htU : f t∈U := by
      apply hδU
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
      exact half_lt_self hδ
    have hP : π (f t)=(t:ℂ) • b k := by
      change π (V k (t:ℂ))=(t:ℂ) • b k
      rw [hA]
      exact Submodule.projectionOnto_apply_left hCW _
    have hk := hRead k (f t) (mem_iInter.mp htU k)
    have hk0 : b.repr (π (f t)) k=(t:ℂ) := by
      rw [hP,map_smul,Finsupp.smul_apply,Basis.repr_self_apply,if_pos rfl,smul_eq_mul,mul_one]
    refine ⟨e.symm (f t),lt_of_le_of_ne hk.1 (fun h↦?_ ),?_⟩
    · have hzero := hk.2.mp h
      rw [hk0] at hzero
      exact ht.ne' (Complex.ofReal_eq_zero.mp hzero)
    · intro j hj
      apply (hRead j (f t) (mem_iInter.mp htU j)).2.mpr
      rw [hP,map_smul,Finsupp.smul_apply,Basis.repr_self_apply,if_neg (Ne.symm hj),smul_zero]

#print axioms actualOriginalPrimitiveAxisDrops_andLocalMax
end CannasHarness.Chapter28ActualOriginalPrimitiveAxisDrops
