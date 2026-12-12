import CannasHarness.Chapter28ActualPrimitiveMovingPlane
import CannasHarness.Chapter28ActualTwoPathLocalMaximum
import CannasHarness.Chapter28ActualMarkedCircleMomentHessian

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Filter Topology Module Matrix
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalPrimitiveLocalMaximum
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
open CannasHarness.Chapter28ActualTwoPathLocalMaximum

variable {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Iₘ" => 𝓘(ℝ,E)

/-- Use the original pulled-back tensor, not a constant fitted area.
Its coefficient on the actual rotating plane is positive on a
whole open neighborhood of zero by native pullback continuity.
There the two-path argument gives the precise local equality locus. -/
theorem actualPolarPlaneHeight_local_neighborhood
    (Ω:SymplecticForm E M) (e:PartialDiffeomorph Iₘ Iₘ M E ∞)
    (h0:(0:E)∈e.target) (p:M) (hBase:e.symm 0=p)
    (hJet:(mfderiv Iₘ Iₘ e.symm 0:E→L[ℝ]E)=ContinuousLinearMap.id ℝ E)
    (f:E→ℝ) (hf:∀ y∈e.target,DifferentiableAt ℝ f y)
    (c:E→L[ℝ]ℂ) (A:ℂ→L[ℝ]E) (hCA:∀z:ℂ,c (A z)=z)
    (hPos:0<Form.eval₂ Ω.form p (A 1) (A Complex.I))
    (hDiff:∀ y∈e.target,∀ w:E,fderiv ℝ f y w=
      (Form.pullback (E:=E) e.symm Ω.form y) ![(2*Real.pi) • A (Complex.I*c y),w]) :
    ∃V:Set E,IsOpen V ∧ (0:E)∈V ∧ V⊆e.target ∧
      ∀y∈V,f y≤f 0 ∧ (f y=f 0 ↔ c y=0) := by
  let pull : Form E E 2 := Form.pullback (E:=E) e.symm Ω.form
  let B (y:E) := actualNativeOrbitBilinear pull y
  let a (y:E) : ℝ := B y (A 1) (A Complex.I)
  let D : E→L[ℝ]E := mfderiv Iₘ Iₘ e.symm (0:E)
  let R : M→(E [⋀^Fin 2]→L[ℝ]ℝ) := fun q↦Ω.form q
  have h0Area : a 0=Form.eval₂ Ω.form p (A 1) (A Complex.I) := by
    change actualNativeOrbitBilinear pull 0 (A 1) (A Complex.I)=_
    rw [actualNativeOrbitBilinear_eval]
    change R (e.symm 0) (fun i↦D (![A 1,A Complex.I] i))=R p ![A 1,A Complex.I]
    have hD : D=ContinuousLinearMap.id ℝ E := hJet
    rw [hBase,hD]
    rfl
  let ev : (E [⋀^Fin 2]→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousAlternatingMap.apply ℝ E ℝ ![A 1,A Complex.I]
  let G : E→(E [⋀^Fin 2]→L[ℝ]ℝ) := fun x↦pull x
  have hEvEq (x:E) : a x=ev (G x) := actualNativeOrbitBilinear_eval pull x (A 1) (A Complex.I)
  have hCont : ContinuousOn a e.target := by
    intro y hy
    have hs := actual_local_pullback_contDiffAt Ω.form Ω.isSymplectic.1 e.symm e.open_target
      e.contMDiffOn_invFun y hy
    have hGa : ContinuousAt G y := hs.continuousAt
    have hEa : ContinuousAt ev (G y) := ev.continuous.continuousAt
    have hEv : ContinuousWithinAt (fun x:E↦ev (G x)) e.target y :=
      (hEa.comp hGa).continuousWithinAt
    exact hEv.congr (fun x _↦hEvEq x) (hEvEq y)
  let U : Set E := e.target∩{y|0<a y}
  have hU : IsOpen U :=
    hCont.isOpen_inter_preimage e.open_target (isOpen_Ioi (a:=(0:ℝ)))
  have hU0 : (0:E)∈U := by
    refine ⟨h0,?_⟩
    change 0<a 0
    rwa [h0Area]
  have hFix (y:E) (hy:y∈U) (hyc:c y=0) : fderiv ℝ f y=0 := by
    apply ContinuousLinearMap.ext
    intro w
    have hd : fderiv ℝ f y w=B y ((2*Real.pi) • A (Complex.I*c y)) w :=
      (hDiff y hy.1 w).trans (actualNativeOrbitBilinear_eval pull y _ w).symm
    simpa [hyc] using hd
  have hPlane (y:E) (hy:y∈U) (z:ℂ) (s:ℝ) (hs:0<s) (hz:z≠0) (he:c y=s • z) :
      fderiv ℝ f y (A z)<0 := by
    have hd : fderiv ℝ f y (A z)=B y ((2*Real.pi) • A (Complex.I*c y)) (A z) :=
      (hDiff y hy.1 (A z)).trans (actualNativeOrbitBilinear_eval pull y _ (A z)).symm
    rw [hd,he,actualComplexPlane_rotation_pair (B y) (actualNativeOrbitBilinear_alt pull y) A]
    exact neg_lt_zero.mpr
      (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hs) (Complex.normSq_pos.mpr hz)) hy.2)
  obtain ⟨V,hV,hV0,hVU,hfV⟩ := actualTwoPath_localMaximum f c A hCA U hU hU0
    (fun y hy↦hf y hy.1) hFix hPlane
  exact ⟨V,hV,hV0,hVU.trans inter_subset_left,hfV⟩

variable {I J K N:Type} [Fintype I] [Fintype K] [DecidableEq I] [Fintype N]
local notation "T" => (I→Circle)
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iʀ" => 𝓘(ℝ,ℝ)
local notation U "ᵒ[" B "]" => Submodule.orthogonalBilin B U
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

/-- Same original native W, same weight frame and same actual
primitive original Lie directions. Each marked primitive moment
component really has an original local maximum. The exact local
equality set in the actual chart is its one-coordinate zero set.
No eventual comparison is extended to all of the manifold. -/
theorem actualOriginalPrimitiveMoment_local_maximum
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
      ∃e:PartialDiffeomorph Iₘ Iₘ M E ∞,p∈e.source ∧ e p=0 ∧ e.symm 0=p ∧
        ∀k:K,
          let m := fun q:M↦μ q (actualMarkedAmbientCircleVelocity C (L.primitive k))
          ∃(c:E→L[ℝ]ℂ)(A:ℂ→L[ℝ]E)(V:Set M),
            (∀z:ℂ,A z=(z • b k:W).val) ∧ (∀z:ℂ,c (A z)=z) ∧
            IsOpen V ∧ p∈V ∧ V⊆e.source ∧ IsLocalMax m p ∧
              ∀q∈V,m q=m p↔c (e q)=0 := by
  letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
  intro b hb
  let B := actualNativeOrbitBilinear Ω.form p
  obtain ⟨hCW,_hFix,hZ⟩ := actualOriginalSameWeightComplement_fixes ψ p C χ hMark Ω hψ W P
    hSplit hB (fun h w↦(hQ h w) ▸ (Q h w).property)
  obtain ⟨e,hp,hc,hBase,hJet,hChart,_hess⟩ :=
    exists_actualOriginalMarkedCircleMomentHessian ψ p C χ hMark Ω μ hμ
  have h0 : (0:E)∈e.target := hc ▸ e.map_source hp
  have hRates := actualMarkedPrimitiveCircleLinearization_weight_lines ψ p C χ hMark W Q P L hQ b hb
  refine ⟨e,hp,hc,hBase,?_⟩
  intro k
  let z := L.primitive k
  let X := actualMarkedAmbientCircleVelocity C z
  let Y := actualMarkedCircleLinearization ψ p C χ hMark z
  let m := fun q:M↦μ q X
  let f := fun y:E↦m (e.symm y)
  obtain ⟨c,A,hA,hCA,hY⟩ :=
    exists_actualPrimitiveMovingPlane W (Wᵒ[B]) hCW P Y (hZ z) b k (hRates k).1 (hRates k).2
  have hPos : 0<Form.eval₂ Ω.form p (A 1) (A Complex.I) := by
    rw [hA,hA,one_smul,nativeJComplex_I_smul,←actualNativeOrbitBilinear_eval]
    change 0<(B.restrict W) (b k) (P.J (b k))
    rw [←hB]
    exact P.compatible_positive (b k) (b.ne_zero k)
  have hS : ContMDiff Iₘ Iʀ ∞ m := hμ.smooth.clm_apply contMDiff_const
  have hF : ContDiffOn ℝ ∞ f e.target :=
    (hS.comp_contMDiffOn e.contMDiffOn_invFun).contDiffOn
  have hDf (y:E) (hy:y∈e.target) : DifferentiableAt ℝ f y :=
    (hF.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  have hE (y:E) (hy:y∈e.target) (w:E) : fderiv ℝ f y w=
      (Form.pullback (E:=E) e.symm Ω.form y) ![(2*Real.pi) • A (Complex.I*c y),w] := by
    have hh := hChart z y hy w
    change fderiv ℝ f y w=(Form.pullback (E:=E) e.symm Ω.form y) ![Y y,w] at hh
    rwa [hY] at hh
  obtain ⟨S,hSopen,hS0,_hST,hSMax⟩ := actualPolarPlaneHeight_local_neighborhood
    Ω e h0 p hBase hJet f hDf c A hCA hPos hE
  let V := e.source∩e ⁻¹' S
  have hV : IsOpen V := e.toOpenPartialHomeomorph.isOpen_inter_preimage hSopen
  have hpV : p∈V := by
    refine ⟨hp,?_⟩
    change e p∈S
    rwa [hc]
  have hFn (q:M) (hq:q∈V) : f (e q)=m q := congrArg m (e.left_inv hq.1)
  have h0m : f 0=m p := congrArg m hBase
  have hm : IsLocalMax m p := by
    filter_upwards [hV.mem_nhds hpV] with q hq
    have hh := (hSMax (e q) hq.2).1
    rwa [hFn q hq,h0m] at hh
  refine ⟨c,A,V,hA,hCA,hV,hpV,inter_subset_left,hm,?_⟩
  intro q hq
  have hh := (hSMax (e q) hq.2).2
  rwa [hFn q hq,h0m] at hh

#print axioms actualPolarPlaneHeight_local_neighborhood
#print axioms actualOriginalPrimitiveMoment_local_maximum
end CannasHarness.Chapter28ActualOriginalPrimitiveLocalMaximum
