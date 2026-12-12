import CannasHarness.Chapter28ActualOriginalPrimitiveLocalMaximum

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Filter Topology Module Matrix BigOperators
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualPrimitiveCommonEqualityChart
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ActualPullback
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

variable {K E:Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The extracted rotating-plane coordinate is forced to equal
the actual basis coordinate of the projection onto the original
slice. In particular the existential linear functions from the
single-component proof cannot be independent fitted coordinates. -/
theorem actualPrimitiveCoordinate_eq_sliceProjection
    (W Z:Submodule ℝ E) (hWZ:IsCompl W Z) (P:NativeCompatibleHermitianData W)
    (Y:E→L[ℝ]E) (c:E→L[ℝ]ℂ) (A:ℂ→L[ℝ]E) (hCA:∀z:ℂ,c (A z)=z)
    (hY:∀x:E,Y x=(2*Real.pi) • A (Complex.I*c x)) (hZ:∀x∈Z,Y x=0) :
    letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
    ∀ (b:Basis K ℂ W) (k:K),(∀z:ℂ,A z=(z • b k:W).val) →
      (∀(j:K),j≠k→∀z:ℂ,Y ((z • b j:W).val)=0) →
      ∀x:E,c x=b.repr (W.projectionOnto Z hWZ x) k := by
  letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
  intro b k hA hOther x
  classical
  let π : E→ₗ[ℝ]W := W.projectionOnto Z hWZ
  have hKill (v:E) (hv:Y v=0) : c v=0 := by
    rw [hY] at hv
    have hn : (2*Real.pi:ℝ)≠0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    have ha : A (Complex.I*c v)=0 := (smul_eq_zero.mp hv).resolve_left hn
    have hv' : Complex.I*c v=0 := by rw [←hCA (Complex.I*c v),ha,map_zero]
    exact (mul_eq_zero.mp hv').resolve_left Complex.I_ne_zero
  have hSub : x-(π x).val∈Z := by
    apply (Submodule.projectionOnto_apply_eq_zero_iff hWZ).mp
    change π (x-(π x).val)=0
    rw [map_sub,show π (π x).val=π x from Submodule.projectionOnto_apply_left hWZ _,sub_self]
  have hcx : c x=c (π x).val := by
    have h := hKill (x-(π x).val) (hZ _ hSub)
    rwa [map_sub,sub_eq_zero] at h
  let w (j:K) : W := b.repr (π x) j • b j
  have hs : (∑ j:K,(w j).val)=(π x).val := by
    have h := congrArg Subtype.val (b.sum_repr (π x))
    simpa only [w,Submodule.coe_sum] using h
  calc
    c x=c (π x).val := hcx
    _=∑ j:K,c (w j).val := by rw [←hs,map_sum]
    _=c (w k).val := by
      apply Finset.sum_eq_single k
      · intro j _ hne
        exact hKill _ (hOther j hne (b.repr (π x) j))
      · exact fun h↦False.elim (h (Finset.mem_univ _))
    _=b.repr (π x) k := by rw [show (w k).val=A (b.repr (π x) k) from (hA _).symm,hCA]

variable {I J N M:Type} [Fintype I] [DecidableEq I] [Fintype N]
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

/-- The simultaneous equality locus of all actual primitive maxima
is the actual fixed complement in a single original normalized
Bochner chart. No orbit coordinates or global convexity are used. -/
theorem exists_actualOriginalPrimitiveCommonEqualityChart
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
      ∃(e:PartialDiffeomorph Iₘ Iₘ M E ∞)(V:Set M),
        IsOpen V ∧ p∈V ∧ V⊆e.source ∧ e p=0 ∧ e.symm 0=p ∧
        (mfderiv Iₘ Iₘ e.symm 0:E→L[ℝ]E)=ContinuousLinearMap.id ℝ E ∧
        IsCompl W (Wᵒ[actualNativeOrbitBilinear Ω.form p]) ∧
        ∀q∈V,(∀k:K,μ q (actualMarkedAmbientCircleVelocity C (L.primitive k))=
            μ p (actualMarkedAmbientCircleVelocity C (L.primitive k))) ↔
          e q∈Wᵒ[actualNativeOrbitBilinear Ω.form p] := by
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
  have hOne (k:K) : ∃S:Set M,IsOpen S ∧ p∈S ∧ S⊆e.source ∧
      ∀q∈S,m k q=m k p↔b.repr (π (e q)) k=0 := by
    let z := L.primitive k
    let Y := actualMarkedCircleLinearization ψ p C χ hMark z
    let f := fun y:E↦m k (e.symm y)
    obtain ⟨c,A,hA,hCA,hY⟩ :=
      exists_actualPrimitiveMovingPlane W Z hCW P Y (hZ z) b k (hRates k).1 (hRates k).2
    have hCoord : ∀x:E,c x=b.repr (π x) k :=
      actualPrimitiveCoordinate_eq_sliceProjection W Z hCW P Y c A hCA hY (hZ z) b k hA (hRates k).2
    have hPos : 0<Form.eval₂ Ω.form p (A 1) (A Complex.I) := by
      rw [hA,hA,one_smul,nativeJComplex_I_smul,←actualNativeOrbitBilinear_eval]
      change 0<(B.restrict W) (b k) (P.J (b k))
      rw [←hB]
      exact P.compatible_positive (b k) (b.ne_zero k)
    have hS : ContMDiff Iₘ Iʀ ∞ (m k) := hμ.smooth.clm_apply contMDiff_const
    have hF : ContDiffOn ℝ ∞ f e.target :=
      (hS.comp_contMDiffOn e.contMDiffOn_invFun).contDiffOn
    have hDf (y:E) (hy:y∈e.target) : DifferentiableAt ℝ f y :=
      (hF.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
    have hE (y:E) (hy:y∈e.target) (w:E) : fderiv ℝ f y w=
        (Form.pullback (E:=E) e.symm Ω.form y) ![(2*Real.pi) • A (Complex.I*c y),w] := by
      have hh := hChart z y hy w
      change fderiv ℝ f y w=(Form.pullback (E:=E) e.symm Ω.form y) ![Y y,w] at hh
      rwa [hY] at hh
    obtain ⟨S,hSopen,hS0,_hST,hSMax⟩ :=
      actualPolarPlaneHeight_local_neighborhood Ω e h0 p hBase hJet f hDf c A hCA hPos hE
    refine ⟨e.source∩e ⁻¹' S,e.toOpenPartialHomeomorph.isOpen_inter_preimage hSopen,⟨hp,?_⟩,
      inter_subset_left,?_⟩
    · change e p∈S
      rwa [hc]
    · intro q hq
      have hFn : f (e q)=m k q := congrArg (m k) (e.left_inv hq.1)
      have h0m : f 0=m k p := congrArg (m k) hBase
      have hh := (hSMax (e q) hq.2).2
      rwa [hFn,h0m,hCoord] at hh
  classical
  choose S hSo hSp _hSs hExt using hOne
  let V := e.source ∩ ⋂k:K,S k
  have hVo : IsOpen V := e.open_source.inter (isOpen_iInter_of_finite hSo)
  have hpV : p∈V := ⟨hp,mem_iInter.mpr hSp⟩
  refine ⟨e,V,hVo,hpV,inter_subset_left,hc,hBase,hJet,hCW,?_⟩
  intro q hq
  have hq' (k:K) : q∈S k := mem_iInter.mp hq.2 k
  change (∀k:K,m k q=m k p) ↔ e q∈Z
  constructor
  · intro h
    apply (Submodule.projectionOnto_apply_eq_zero_iff hCW).mp
    apply b.repr.injective
    ext k
    rw [map_zero,Finsupp.zero_apply]
    exact (hExt k q (hq' k)).mp (h k)
  · intro hei k
    apply (hExt k q (hq' k)).mpr
    change b.repr (W.projectionOnto Z hCW (e q)) k=0
    rw [(Submodule.projectionOnto_apply_eq_zero_iff hCW).mpr hei,map_zero,Finsupp.zero_apply]

#print axioms actualPrimitiveCoordinate_eq_sliceProjection
#print axioms exists_actualOriginalPrimitiveCommonEqualityChart
end CannasHarness.Chapter28ActualPrimitiveCommonEqualityChart
