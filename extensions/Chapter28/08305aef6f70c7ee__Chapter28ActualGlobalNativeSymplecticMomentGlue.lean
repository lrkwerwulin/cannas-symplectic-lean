import CannasHarness.Chapter28ActualNativeLocalFormTransport
import CannasHarness.Chapter28ActualRelativeGaugeSymplecticCriterion
import CannasHarness.Chapter28ActualRelativePhaseSymplecticCorrection
import CannasHarness.Chapter28ActualGlobalSmoothMultiplicativeMomentGlue
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 27000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter28ActualGlobalNativeSymplecticMomentGlue
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualNativeLocalFormTransport
open CannasHarness.Chapter28ActualRelativeGaugeSymplecticCriterion
open CannasHarness.Chapter28ActualIntrinsicRelativeGaugeJet
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualRelativePhaseSymplecticCorrection
open CannasHarness.Chapter28ActualMarkedPhaseCurvature
open CannasHarness.Chapter28RelativeCornerSymplecticShear
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeSmoothMomentPhaseGauge
open CannasHarness.Chapter28ActualGlobalSmoothMultiplicativeMomentGlue
open CannasHarness.Chapter28ActualMomentOpenCoverHomeomorphismGlue
open CannasHarness.Chapter28ActualGeneratingPhaseGlobalMomentGlue

variable {E F M N K J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace F N]
  [Fintype K] [Fintype J] [DecidableEq K]
  [MulAction (K→Circle) M] [MulAction (K→Circle) N] [ContinuousSMul (K→Circle) N]
  [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "V" => (K→ℝ)
local notation "T" => (K→Circle)
local notation "Iᴹ" => 𝓘(ℝ,E)
local notation "Iᴺ" => 𝓘(ℝ,F)
local notation "Iᵀ" => 𝓘(ℝ,CircleProductModel K)

/-- Genuine GLOBAL native equivariant symplectomorphism from actual
local symplectic comparisons and actual relative smooth phase
transitions of symmetric intrinsic logarithmic derivative. The
cochain, radial primitive and global map are genuinely constructed.
This does not assume the final equivalence as local geometric input. -/
theorem exists_actual_global_native_symplectic_moment_glue
    (hAct : letI := standardCircleProductChartedSpace K
      ContMDiff (Iᵀ.prod Iᴺ) Iᴺ ∞ (fun p : T×N↦p.1•p.2))
    (Ω : SymplecticForm E M) (Ψ : SymplecticForm F N)
    (hPres : ∀ t : T,∀ y : N,Form.pullback (fun z : N↦t•z) Ψ.form y=Ψ.form y)
    (μ : M→V) (ν : N→V) (hμ : ContMDiff Iᴹ 𝓘(ℝ,V) ∞ μ) (hν : ContMDiff Iᴺ 𝓘(ℝ,V) ∞ ν)
    (hInvM : ∀ a : T,∀ x,μ (a•x)=μ x) (hInvN : ∀ a : T,∀ y,ν (a•y)=ν y)
    (hHam : ∀ (r : V) (y : N) (w : F),mfderiv Iᴺ 𝓘(ℝ,ℝ) (fun z↦cornerDot (ν z) r) y w=
      Ψ.form y ![actualStockPeriodGenerator (K:=K) (E:=F) y r,w])
    (S : Set V) (hS : IsCompact S) (hConv : Convex ℝ S) (hInt : (interior S).Nonempty)
    (hM : ∀ x,μ x∈S) (hN : ∀ y,ν y∈S)
    (U : J→Set V) (hU : ∀ i,IsOpen (U i)) (hCover : S⊆⋃ i,U i)
    (D : ActualMomentOpenComparisons μ ν U)
    (hLocalF : ∀i,ContMDiff Iᴹ Iᴺ ∞
      (fun x:actualNativeMomentOpen μ hμ.continuous (U i) (hU i)=>(D.patch i x:N)))
    (hLocalG : ∀i,ContMDiff Iᴺ Iᴹ ∞
      (fun y:actualNativeMomentOpen ν hν.continuous (U i) (hU i)=>((D.patch i).symm y:M)))
    (hLocalSym : ∀i,
      Form.pullback (E:=E) (F:=F) (fun x:actualNativeMomentOpen μ hμ.continuous (U i) (hU i)=>(D.patch i x:N)) Ψ.form =
      Form.pullback (E:=E) (F:=E) (Subtype.val : actualNativeMomentOpen μ hμ.continuous (U i) (hU i)→M) Ω.form)
    (hEquiv : ∀i (a : T) (x : M) (hx : μ x∈U i) (hax : μ (a•x)∈U i),
      (D.patch i ⟨a•x,hax⟩:N)=a•(D.patch i ⟨x,hx⟩:N))
    (g : J→J→V→T)
    (hg : ∀ i j k,ContDiffOn ℝ ∞ (fun x=>(g i j x k:ℂ)) ((S∩U i)∩U j))
    (hG : ∀ k i j x,x∈S→x∈U k→x∈U i→x∈U j→g k i x*g i j x=g k j x)
    (hTrans : ∀ i j (x : M) (hi : μ x∈U i) (hj : μ x∈U j),
      (D.patch j ⟨x,hj⟩:N)=g i j (μ x)•(D.patch i ⟨x,hi⟩:N))
    (hSym : ∀i j x,x∈S∩(U i∩U j)→∀ u v : V,
      cornerDot v (actualMarkedPhaseLog S (g i j) x u)=cornerDot u (actualMarkedPhaseLog S (g i j) x v)) :
    ∃ e : Diffeomorph Iᴹ Iᴺ M N ∞,(∀x,ν (e x)=μ x) ∧
      (∀a : T,∀x,e (a•x)=a•e x) ∧ IsSymplectomorphism Ω Ψ e := by
  obtain ⟨b,hb,hCob,hZ⟩ :=
    exists_actualDefectFreeRelativePhaseOfCocycle S hS hConv hInt U hU hCover g hg hG hSym
  let V₀ (i : J) := actualNativeMomentOpen μ hμ.continuous (U i) (hU i)
  let W₀ (i : J) := actualNativeMomentOpen ν hν.continuous (U i) (hU i)
  have hC (i : J) := actualRelativeCircleProductPhase_continuousOn (b i) (S∩U i) (hb i)
  let A (i : J) : W₀ i≃ₜW₀ i := actualMomentTargetGauge ν hν.continuous hInvN S (U i) hN (b i) (hC i)
  let D' : ActualMomentOpenComparisons μ ν U :=
    ⟨fun i=>(D.patch i).trans (A i),fun i x=>
      (actualMomentTargetGauge_moment ν hν.continuous hInvN S (U i) hN (b i) (hC i) (D.patch i x)).trans
        (D.moment i x)⟩
  have hGauge (i : J) : ContMDiff Iᴺ Iᴺ ∞ (A i) ∧ ContMDiff Iᴺ Iᴺ ∞ (A i).symm :=
    actualNativeRelativeMomentTargetGauge_smooth Iᴺ hAct ν hν hInvN S (U i) (hU i) hN (b i) (hb i)
  have hDF (i : J) : ContMDiff Iᴹ Iᴺ ∞ (fun x:V₀ i=>(D'.patch i x:N)) := by
    let eD (x : V₀ i) : W₀ i := D.patch i x
    have he : ContMDiff Iᴹ Iᴺ ∞ eD :=
      (ContMDiff.subtypeVal_comp_iff (W₀ i) eD).mp (hLocalF i)
    exact contMDiff_subtype_val.comp ((hGauge i).1.comp he)
  have hDG (i : J) : ContMDiff Iᴺ Iᴹ ∞ (fun y:W₀ i=>((D'.patch i).symm y:M)) := by
    let eD (y : W₀ i) : V₀ i := (D.patch i).symm y
    have he : ContMDiff Iᴺ Iᴹ ∞ eD :=
      (ContMDiff.subtypeVal_comp_iff (V₀ i) eD).mp (hLocalG i)
    exact contMDiff_subtype_val.comp (he.comp (hGauge i).2)
  have hAdj (i : J) (x : M) (hx : μ x∈U i) :
      (D'.patch i ⟨x,hx⟩:N)=(b i (μ x))⁻¹ • (D.patch i ⟨x,hx⟩:N) := by
    change (b i (ν (D.patch i ⟨x,hx⟩)))⁻¹ • (D.patch i ⟨x,hx⟩:N)=_
    rw [D.moment i ⟨x,hx⟩]
  have hOverlap (i j : J) (x : M) (hi : μ x∈U i) (hj : μ x∈U j) :
      (D'.patch i ⟨x,hi⟩ : N)=D'.patch j ⟨x,hj⟩ := by
    have he := hCob i j (μ x) ⟨hM x,hi,hj⟩
    rw [hAdj i x hi,hAdj j x hj,hTrans i j x hi hj,he,←mul_smul,mul_inv_rev,mul_assoc,
      inv_mul_cancel,mul_one]
  have hMu (x : M) : ∃i,μ x∈U i := mem_iUnion.mp (hCover (hM x))
  have hNu (y : N) : ∃i,ν y∈U i := mem_iUnion.mp (hCover (hN y))
  obtain ⟨e,heM,he⟩ := actualMomentOpenComparisons_glue_native_diffeomorph Iᴹ Iᴺ μ ν hμ.continuous
    hν.continuous U hU hMu hNu D' hDF hDG hOverlap
  refine ⟨e,heM,?_,?_⟩
  · intro t x
    obtain ⟨i,hi⟩ := hMu x
    have hti : μ (t•x)∈U i := (hInvM t x).symm ▸ hi
    rw [he i (t•x) hti,he i x hi,hAdj i (t•x) hti,hAdj i x hi,hInvM t x,hEquiv i t x hi hti,
      ←mul_smul,←mul_smul,mul_comm]
  · change Form.pullback (E:=E) (F:=F) e Ψ.form=Ω.form
    funext p
    obtain ⟨i,hi⟩ := hMu p
    let x : V₀ i := ⟨p,hi⟩
    let f : V₀ i→N := fun z↦(D.patch i z:N)
    let c : N→N := actualNativeRelativeGauge ν (fun q↦(b i q)⁻¹)
    let f' : V₀ i→N := fun z↦(D'.patch i z:N)
    have he' : e ∘ (Subtype.val : V₀ i→M)=f' := funext fun z↦he i z.val z.property
    have hf' : c ∘ f=f' := rfl
    have hz : ν (f x)∈U i := (D.moment i x).symm ▸ hi
    have hs : ContMDiffAt Iᴺ Iᴺ ∞ c (f x) := by
      let y : W₀ i := ⟨f x,hz⟩
      have hfC : ContMDiff Iᴺ Iᴺ ∞ (fun y:W₀ i↦c y) :=
        contMDiff_subtype_val.comp (hGauge i).1
      exact (contMDiffAt_subtype_iff (x:=y)).mp (hfC y)
    have hbInv (k : K) : ContDiffOn ℝ ∞ (fun q=>(((b i q)⁻¹) k:ℂ)) (S∩U i) :=
      actualRelativePhaseInv_smooth (S∩U i) (b i) (hb i) k
    have hz0 := actualRelativePhaseInv_defect S (U i) (uniqueDiffOn_convex hConv hInt)
      (hU i) (b i) (hb i) (ν (f x)) ⟨hN _,hz⟩
    rw [hZ i _ ⟨hN _,hz⟩,neg_zero] at hz0
    have hCpull := actualIntrinsicRelativeGauge_pullback_eq_of_defect_zero hAct Ψ.form hPres
      ν hν hInvN hHam S (U i) (hU i) hN (fun q↦(b i q)⁻¹) hbInv (f x) hz hz0
    have hRestr : Form.pullback (E:=E) (F:=F) f' Ψ.form x=Form.pullback (E:=E) (F:=E) (Subtype.val : V₀ i→M) Ω.form x := by
      rw [←hf',actualNativeForm_pullback_comp_at (E:=E) (F:=F) (G:=F) f c Ψ.form x
        (((hLocalF i) x).mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))]
      have h1 : Form.pullback (E:=E) (F:=F) f (Form.pullback (E:=F) (F:=F) c Ψ.form) x=Form.pullback (E:=E) (F:=F) f Ψ.form x := by
        exact congrArg (fun B : F [⋀^Fin 2]→L[ℝ] ℝ↦
          B.compContinuousLinearMap (mfderiv Iᴹ Iᴺ f x)) hCpull
      rw [h1]
      exact congrFun (hLocalSym i) x
    have hV : MDifferentiableAt Iᴹ Iᴹ (Subtype.val : V₀ i→M) x :=
      ((contMDiff_subtype_val (I:=Iᴹ) (n:=∞)) x).mdifferentiableAt (by simp)
    calc
      Form.pullback (E:=E) (F:=F) e Ψ.form p =
          Form.pullback (E:=E) (F:=E) (Subtype.val : V₀ i→M) (Form.pullback (E:=E) (F:=F) e Ψ.form) x :=
        (actualNativeForm_openSubtype_pullback (V₀ i) x _).symm
      _ = Form.pullback (E:=E) (F:=F) (e ∘ (Subtype.val : V₀ i→M)) Ψ.form x :=
        (actualNativeForm_pullback_comp_at (E:=E) (F:=E) (G:=F) (Subtype.val : V₀ i→M) e Ψ.form x hV
          (e.contMDiff.mdifferentiableAt (by simp : (∞:ℕ∞ω)≠0))).symm
      _ = Form.pullback (E:=E) (F:=E) (Subtype.val : V₀ i→M) Ω.form x := by rw [he',hRestr]
      _ = Ω.form p := actualNativeForm_openSubtype_pullback (V₀ i) x Ω.form
end CannasHarness.Chapter28ActualGlobalNativeSymplecticMomentGlue
