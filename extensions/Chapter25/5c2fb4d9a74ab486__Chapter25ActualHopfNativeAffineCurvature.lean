import CannasHarness.Chapter25ActualHopfNativeBaseCurvature
import CannasHarness.Chapter25ActualHopfNativeAffineConnection
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! §25.5, p.161 b004(a), on the actual original round Hopf bundle:
the non-exact affine direction f dg has curvature shift df ∧ dg.
Use the same native cap clocks, original α, and original descended β.
No general connection space or integration is installed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 550000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeAffineCurvature
open Set Function Complex ComplexConjugate Bundle
open scoped ContDiff Manifold Bundle
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativeConnectionSplit
open CannasHarness.Chapter25ActualHopfNativeConnectionCoordinates
open CannasHarness.Chapter25ActualHopfNativeTotalCurvature
open CannasHarness.Chapter25ActualHopfNativeBaseCurvature
open CannasHarness.Chapter25ActualHopfNativeAffineConnection
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart (bookRoundSphereDenominator
  bookRoundSphereDenominator_pos)

attribute [local instance] hopfS3ChartedSpace hopfS3_real_isManifold
  bookRoundSphereChartedSpace bookRoundSphere_real_isManifold
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IBR" => ModelWithCorners.prod IB IR
local notation "IBB" => ModelWithCorners.tangent IB
local notation "IRB" => ModelWithCorners.tangent IR
local notation "BB" => TangentBundle IB HopfS2
local notation "RB" => TangentBundle IR ℝ
local notation "D" => bookRoundSphereDenominator

/-- The actual native real cotangent differential of a base function. -/
def actualHopfRealBaseDifferential (f : HopfS2 → ℝ) (b : HopfS2) :
    TangentSpace IB b →L[ℝ] ℝ :=
  mfderiv IB IR f b

/-- The genuine basic one-form f dg on the original round base. -/
def actualHopfFGCovector (f g : HopfS2 → ℝ) : ActualHopfBaseCovector :=
  fun b => (f b) • actualHopfRealBaseDifferential g b

theorem actualHopfFGCovector_eval_contMDiff (f g : HopfS2 → ℝ)
    (hf : ContMDiff IB IR ∞ f) (hg : ContMDiff IB IR ∞ g) :
    ContMDiff IBB IR ∞ (fun p : BB => actualHopfFGCovector f g p.1 p.2) := by
  let A : BB → ℝ := fun p => f p.1
  let B : BB → ℝ := fun p => actualHopfRealBaseDifferential g p.1 p.2
  have hA : ContMDiff IBB IR ∞ A := hf.comp (contMDiff_proj (TangentSpace IB))
  have hT : ContMDiff IBB IRB ∞ (tangentMap IB IR g) :=
    hg.contMDiff_tangentMap (by simp)
  have hEv : ContMDiff IRB IR ∞ (fun p : RB => (p.2 : ℝ)) := by
    have hp : ContMDiff IRB (ModelWithCorners.prod IR IR) ∞
        (tangentBundleModelSpaceHomeomorph IR : RB → ModelProd ℝ ℝ) :=
      contMDiff_tangentBundleModelSpaceHomeomorph
    have hq : ContMDiff (ModelWithCorners.prod IR IR) IR ∞ (fun p : ModelProd ℝ ℝ => p.2) := by
      rw [← modelWithCornersSelf_prod]
      exact (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contMDiff
    exact hq.comp hp
  have hB : ContMDiff IBB IR ∞ B := hEv.comp hT
  have hm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1*p.2) :=
    (show ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ → ℝ) from contDiff_fst).mul
      (show ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ) from contDiff_snd)
  have hP : ContMDiff IBB 𝓘(ℝ,ℝ × ℝ) ∞ (fun p : BB => (A p,B p)) :=
    hA.prodMk_space hB
  change ContMDiff IBB IR ∞ ((fun p : ℝ × ℝ => p.1*p.2) ∘ (fun p : BB => (A p,B p)))
  exact hm.contMDiff.comp hP

/-- Actual shifted base curvature β + t df ∧ dg, with true native
differentials and the original β. -/
def actualHopfFGAffineBaseCurvature (f g : HopfS2 → ℝ) (t : ℝ) (b : HopfS2) :
    TangentSpace IB b →L[ℝ] TangentSpace IB b →L[ℝ] ℝ :=
  let A := actualHopfRealBaseDifferential f b
  let B := actualHopfRealBaseDifferential g b
  actualHopfBaseCurvature b + t • (A.smulRight B - B.smulRight A)

theorem actualHopfFGAffineBaseCurvature_apply (f g : HopfS2 → ℝ) (t : ℝ)
    (b : HopfS2) (u v : TangentSpace IB b) :
    actualHopfFGAffineBaseCurvature f g t b u v =
      actualHopfBaseCurvature b u v + t *
        (actualHopfRealBaseDifferential f b u * actualHopfRealBaseDifferential g b v -
          actualHopfRealBaseDifferential g b u * actualHopfRealBaseDifferential f b v) := rfl

theorem actualHopfFGAffineBaseCurvature_alternating (f g : HopfS2 → ℝ) (t : ℝ)
    (b : HopfS2) (u : TangentSpace IB b) :
    actualHopfFGAffineBaseCurvature f g t b u u = 0 := by
  rw [actualHopfFGAffineBaseCurvature_apply,actualHopfBaseCurvature_alternating,mul_comm
    (actualHopfRealBaseDifferential g b u),sub_self,mul_zero,add_zero]

abbrev actualHopfAffineClockPoint (i : Fin 2) (a : ℝ) (p : ℂ × ℝ) : HopfS3 :=
  ((actualHopfCapClockChart i a).symm p).val

private theorem clockPoint_eq_param (i : Fin 2) (a : ℝ) :
    actualHopfAffineClockPoint i a = actualHopfCapParam i := by
  funext p
  change ((actualHopfCapClockChart i a).symm p).val = actualHopfCapParam i p
  rw [actualHopfCapClockChart_inverse]
  rfl

private theorem baseParam_smooth (i : Fin 2) :
    ContMDiff IB IB ∞ (actualHopfBaseCapParam i) :=
  (contMDiff_subtype_val (U := hopfCapOpen i)).comp (actualCapStereoInverse_contMDiff i)

private theorem clockPoint_projects (i : Fin 2) (a : ℝ) :
    actualHopfRound ∘ actualHopfAffineClockPoint i a =
      actualHopfBaseCapParam i ∘ (Prod.fst : ℂ × ℝ → ℂ) := by
  rw [clockPoint_eq_param]
  exact funext (actualHopfCapParam_projects i)

private theorem clockPoint_projected_derivative (i : Fin 2) (a : ℝ) (p s : ℂ × ℝ) :
    mfderiv IT IB actualHopfRound (actualHopfAffineClockPoint i a p)
      (mfderiv IBR IT (actualHopfAffineClockPoint i a) p s) =
    mfderiv IB IB (actualHopfBaseCapParam i) p.1 s.1 := by
  let Z := actualHopfAffineClockPoint i a
  let B := actualHopfBaseCapParam i
  have hC : ContMDiff IBR IT ∞ Z := by
    change ContMDiff IBR IT ∞ (actualHopfAffineClockPoint i a)
    rw [clockPoint_eq_param]
    exact actualHopfCapParam_contMDiff i
  have hZ : MDifferentiableAt IBR IT Z p := hC.mdifferentiableAt (by simp)
  have hP : MDifferentiableAt IT IB actualHopfRound (Z p) :=
    actualHopfRound_contMDiff.mdifferentiableAt (by simp)
  have hB : MDifferentiableAt IB IB B p.1 :=
    (baseParam_smooth i).mdifferentiableAt (by simp)
  have hF : MDifferentiableAt IBR IB (Prod.fst : ℂ × ℝ → ℂ) p := mdifferentiableAt_fst
  have h₁ := mfderiv_comp_apply (f := Z) (g := actualHopfRound) p hP hZ s
  have h₂ := mfderiv_comp_apply (f := (Prod.fst : ℂ × ℝ → ℂ)) (g := B) p hB hF s
  rw [mfderiv_fst] at h₂
  change mfderiv IBR IB (B ∘ Prod.fst) p s = mfderiv IB IB B p.1 s.1 at h₂
  have he : actualHopfRound ∘ Z = B ∘ Prod.fst := clockPoint_projects i a
  rw [he] at h₁
  exact h₁.symm.trans h₂

private theorem clockBaseFunction_derivative (f : HopfS2 → ℝ) (hf : ContMDiff IB IR ∞ f)
    (i : Fin 2) (a : ℝ) (p s : ℂ × ℝ) :
    actualHopfRealBaseDifferential f (actualHopfRound (actualHopfAffineClockPoint i a p))
      (mfderiv IT IB actualHopfRound (actualHopfAffineClockPoint i a p)
        (mfderiv IBR IT (actualHopfAffineClockPoint i a) p s)) =
     fderiv ℝ (f ∘ actualHopfBaseCapParam i) p.1 s.1 := by
  let Z := actualHopfAffineClockPoint i a
  let B := actualHopfBaseCapParam i
  let u : ℂ := mfderiv IB IB B p.1 s.1
  have hU : mfderiv IT IB actualHopfRound (Z p)
      (mfderiv IBR IT Z p s) = u := clockPoint_projected_derivative i a p s
  have hZ : actualHopfRound (Z p) = B p.1 := congrFun (clockPoint_projects i a) p
  have hP : MDifferentiableAt IB IR f (B p.1) := hf.mdifferentiableAt (by simp)
  have hB : MDifferentiableAt IB IB B p.1 :=
    (baseParam_smooth i).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply (f := B) (g := f) p.1 hP hB s.1
  rw [mfderiv_eq_fderiv] at h
  exact (congrArg (fun v : ℂ => actualHopfRealBaseDifferential f (actualHopfRound (Z p)) v) hU).trans
    ((congrArg (fun b : HopfS2 => actualHopfRealBaseDifferential f b u) hZ).trans h.symm)

/-- The actual affine connection's coefficients in the original
clock chart. The input vectors are constant coordinate vectors. -/
def actualHopfFGClockCoeff (f g : HopfS2 → ℝ) (t : ℝ)
    (i : Fin 2) (a : ℝ) (p s : ℂ × ℝ) : ℝ :=
  actualHopfAffineConnection (actualHopfFGCovector f g) t (actualHopfAffineClockPoint i a p)
    (mfderiv IBR IT (actualHopfAffineClockPoint i a) p s)

theorem actualHopfFGClockCoeff_formula (f g : HopfS2 → ℝ) (hg : ContMDiff IB IR ∞ g)
    (t : ℝ) (i : Fin 2) (a : ℝ) (p s : ℂ × ℝ) :
    actualHopfFGClockCoeff f g t i a p s = actualHopfClockConnectionCoeff i a p s +
      t * (f (actualHopfBaseCapParam i p.1) * fderiv ℝ (g ∘ actualHopfBaseCapParam i) p.1 s.1) := by
  let Z := actualHopfAffineClockPoint i a
  let B := actualHopfBaseCapParam i
  have hZ : actualHopfRound (Z p) = B p.1 := congrFun (clockPoint_projects i a) p
  have he := actualHopfAffineConnection_apply (actualHopfFGCovector f g) t (Z p)
    (mfderiv IBR IT Z p s)
  change actualHopfFGClockCoeff f g t i a p s = actualHopfClockConnectionCoeff i a p s + t *
    (f (actualHopfRound (Z p)) *
      actualHopfRealBaseDifferential g (actualHopfRound (Z p))
        (mfderiv IT IB actualHopfRound (Z p) (mfderiv IBR IT Z p s))) at he
  rw [clockBaseFunction_derivative g hg i a p s,hZ] at he
  exact he

private theorem clockOriginalCoeff_diff (i : Fin 2) (a : ℝ) (p s : ℂ × ℝ) :
    DifferentiableAt ℝ (fun q => actualHopfClockConnectionCoeff i a q s) p := by
  have he : (fun q => actualHopfClockConnectionCoeff i a q s) =
      fun q : ℂ × ℝ => -(conj q.1*s.1).im / D q.1 + s.2 := by
    funext q
    change actualHopfConnection (actualHopfAffineClockPoint i a q)
      (mfderiv IBR IT (actualHopfAffineClockPoint i a) q s) = _
    rw [clockPoint_eq_param]
    rcases q with ⟨w,t⟩
    rcases s with ⟨v,c⟩
    exact actualHopfConnection_capParam i w v t c
  rw [he]
  have hD : DifferentiableAt ℝ D p.1 := by
    change DifferentiableAt ℝ (fun x : ℂ => 1 + (x.re*x.re + x.im*x.im)) p.1
    exact (differentiableAt_const _).add
      ((Complex.reCLM.differentiableAt.mul Complex.reCLM.differentiableAt).add
        (Complex.imCLM.differentiableAt.mul Complex.imCLM.differentiableAt))
  have hI : DifferentiableAt ℝ (fun x : ℂ => (D x)⁻¹) p.1 :=
    hD.inv (bookRoundSphereDenominator_pos p.1).ne'
  have hN : DifferentiableAt ℝ (fun x : ℂ => -(conj x*s.1).im) p.1 :=
    (Complex.imCLM.differentiableAt.comp p.1
      (((Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt).mul_const s.1)).neg
  have hk : DifferentiableAt ℝ (fun x : ℂ => -(conj x*s.1).im / D x) p.1 := by
    simp only [div_eq_mul_inv]
    exact hN.mul hI
  have hp : DifferentiableAt ℝ (Prod.fst : ℂ × ℝ → ℂ) p :=
    hasFDerivAt_fst.differentiableAt
  exact (hk.comp p hp).add (differentiableAt_const s.2)

private theorem clockProduct_differential {F G : ℂ → ℝ} (p u v : ℂ × ℝ) (t : ℝ)
    (hF : DifferentiableAt ℝ F p.1) (hG : DifferentiableAt ℝ (fderiv ℝ G) p.1) :
    ∃ L : (ℂ × ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun q : ℂ × ℝ => t * (F q.1 * fderiv ℝ G q.1 v.1)) L p ∧
      L u = t * (F p.1 * fderiv ℝ (fderiv ℝ G) p.1 u.1 v.1 +
        fderiv ℝ G p.1 v.1 * fderiv ℝ F p.1 u.1) := by
  let S : (ℂ × ℝ) →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ ℝ
  let E : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v.1
  have hE : HasFDerivAt (fun x : ℂ => E (fderiv ℝ G x))
      (E.comp (fderiv ℝ (fderiv ℝ G) p.1)) p.1 :=
    E.hasFDerivAt.comp p.1 hG.hasFDerivAt
  have h₁ : HasFDerivAt (fun q : ℂ × ℝ => F q.1)
      ((fderiv ℝ F p.1).comp S) p := hF.hasFDerivAt.comp p hasFDerivAt_fst
  have h₂ : HasFDerivAt (fun q : ℂ × ℝ => fderiv ℝ G q.1 v.1)
      ((E.comp (fderiv ℝ (fderiv ℝ G) p.1)).comp S) p :=
    hE.comp p hasFDerivAt_fst
  have h := (h₁.mul h₂).const_mul t
  exact ⟨_,h,rfl⟩

private theorem two_le_infty : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by
  change (↑(2 : ℕ∞) : ℕ∞ω) ≤ (↑(⊤ : ℕ∞) : ℕ∞ω)
  exact WithTop.coe_le_coe.2 le_top

/-- The actual total-space exterior in the original clock chart, not
an exterior derivative on an auxiliary chart model of the bundle. -/
def actualHopfFGClockExterior (f g : HopfS2 → ℝ) (t : ℝ)
    (i : Fin 2) (a : ℝ) (p u v : ℂ × ℝ) : ℝ :=
  fderiv ℝ (fun q => actualHopfFGClockCoeff f g t i a q v) p u -
    fderiv ℝ (fun q => actualHopfFGClockCoeff f g t i a q u) p v

theorem actualHopfFGClockExterior_eq_base_curvature (f g : HopfS2 → ℝ)
    (hf : ContMDiff IB IR ∞ f) (hg : ContMDiff IB IR ∞ g)
    (t : ℝ) (i : Fin 2) (a : ℝ) (p u v : ℂ × ℝ) :
    actualHopfFGClockExterior f g t i a p u v =
      actualHopfFGAffineBaseCurvature f g t (actualHopfRound (actualHopfAffineClockPoint i a p))
        (mfderiv IT IB actualHopfRound (actualHopfAffineClockPoint i a p)
          (mfderiv IBR IT (actualHopfAffineClockPoint i a) p u))
        (mfderiv IT IB actualHopfRound (actualHopfAffineClockPoint i a p)
          (mfderiv IBR IT (actualHopfAffineClockPoint i a) p v)) := by
  let F : ℂ → ℝ := f ∘ actualHopfBaseCapParam i
  let G : ℂ → ℝ := g ∘ actualHopfBaseCapParam i
  have hF : ContDiff ℝ ∞ F := (hf.comp (baseParam_smooth i)).contDiff
  have hG : ContDiff ℝ ∞ G := (hg.comp (baseParam_smooth i)).contDiff
  have hG' : ContDiffAt ℝ ∞ G p.1 := hG.contDiffAt
  have h21 : (1 : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) := two_le_infty
  have hQ : DifferentiableAt ℝ (fderiv ℝ G) p.1 :=
    (hG'.fderiv_right (m := 1) h21).differentiableAt one_ne_zero
  have hs : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using two_le_infty
  have hSymm : IsSymmSndFDerivAt ℝ G p.1 := hG'.isSymmSndFDerivAt hs
  have hD (s w : ℂ × ℝ) :
      fderiv ℝ (fun q => actualHopfFGClockCoeff f g t i a q s) p w =
        fderiv ℝ (fun q => actualHopfClockConnectionCoeff i a q s) p w +
          t * (F p.1 * fderiv ℝ (fderiv ℝ G) p.1 w.1 s.1 +
            fderiv ℝ G p.1 s.1 * fderiv ℝ F p.1 w.1) := by
    have he : (fun q => actualHopfFGClockCoeff f g t i a q s) =
      (fun q : ℂ × ℝ => actualHopfClockConnectionCoeff i a q s +
        t * (F q.1 * fderiv ℝ G q.1 s.1)) :=
      funext (fun q => actualHopfFGClockCoeff_formula f g hg t i a q s)
    obtain ⟨L,hL,hE⟩ := clockProduct_differential p w s t
      (hF.differentiable (by simp) p.1) hQ
    have hOld := (clockOriginalCoeff_diff i a p s).hasFDerivAt
    have h := congrArg (fun K : ℂ × ℝ →L[ℝ] ℝ => K w) (hOld.add hL).fderiv
    rw [he]
    change fderiv ℝ (fun q : ℂ × ℝ => actualHopfClockConnectionCoeff i a q s +
        t * (F q.1 * fderiv ℝ G q.1 s.1)) p w =
      fderiv ℝ (fun q => actualHopfClockConnectionCoeff i a q s) p w + L w at h
    exact h.trans (congrArg (fun x : ℝ =>
      fderiv ℝ (fun q => actualHopfClockConnectionCoeff i a q s) p w + x) hE)
  have hβ := actualHopfGlobalPulledCurvature_in_clock i a p u v
  have hExt : actualHopfFGClockExterior f g t i a p u v =
      (fderiv ℝ (fun q => actualHopfClockConnectionCoeff i a q v) p u -
        fderiv ℝ (fun q => actualHopfClockConnectionCoeff i a q u) p v) +
        t * (fderiv ℝ F p.1 u.1 * fderiv ℝ G p.1 v.1 -
          fderiv ℝ F p.1 v.1 * fderiv ℝ G p.1 u.1) := by
    unfold actualHopfFGClockExterior
    rw [hD v u,hD u v,hSymm.eq u.1 v.1]
    ring
  rw [hExt,hβ]
  rw [actualHopfFGAffineBaseCurvature_apply]
  unfold actualHopfGlobalPulledCurvature
  rw [clockBaseFunction_derivative f hf i a p u,clockBaseFunction_derivative f hf i a p v,
    clockBaseFunction_derivative g hg i a p u,clockBaseFunction_derivative g hg i a p v]
  ring

/-- Same base tensor pulled back by the actual native tangent map. -/
def actualHopfFGAffinePulledCurvature (f g : HopfS2 → ℝ) (t : ℝ)
    (z : HopfS3) (u v : TangentSpace IT z) : ℝ :=
  actualHopfFGAffineBaseCurvature f g t (actualHopfRound z)
    (mfderiv IT IB actualHopfRound z u) (mfderiv IT IB actualHopfRound z v)

theorem actualHopfFGAffinePulledCurvature_horizontal (f g : HopfS2 → ℝ) (t : ℝ)
    (z : HopfS3) (u v : TangentSpace IT z)
    (hu : u ∈ (mfderiv IT IB actualHopfRound z).ker) :
    actualHopfFGAffinePulledCurvature f g t z u v = 0 ∧
      actualHopfFGAffinePulledCurvature f g t z v u = 0 := by
  have h0 : mfderiv IT IB actualHopfRound z u = 0 := hu
  unfold actualHopfFGAffinePulledCurvature
  rw [h0]
  constructor
  · rw [map_zero,zero_apply]
  · exact (actualHopfFGAffineBaseCurvature f g t (actualHopfRound z)
      (mfderiv IT IB actualHopfRound z v)).map_zero

theorem actualHopfFGAffinePulledCurvature_invariant (f g : HopfS2 → ℝ) (t : ℝ)
    (k : RadianGroup) (z : HopfS3) (u v : TangentSpace IT z) :
    actualHopfFGAffinePulledCurvature f g t (rotate k z)
      (mfderiv IT IT (rotate k) z u) (mfderiv IT IT (rotate k) z v) =
      actualHopfFGAffinePulledCurvature f g t z u v := by
  have hP : MDifferentiableAt IT IB actualHopfRound (rotate k z) :=
    actualHopfRound_contMDiff.mdifferentiableAt (by simp)
  have hR : MDifferentiableAt IT IT (rotate k) z :=
    (actualHopfConnection_rotate_contMDiff k).mdifferentiableAt (by simp)
  have he : actualHopfRound ∘ rotate k = actualHopfRound :=
    funext (actualHopfRound_rotation k)
  have hD (x : TangentSpace IT z) :
      mfderiv IT IB actualHopfRound (rotate k z) (mfderiv IT IT (rotate k) z x) =
        mfderiv IT IB actualHopfRound z x := by
    have h := mfderiv_comp_apply (f := rotate k) (g := actualHopfRound) z hP hR x
    rw [he] at h
    exact h.symm
  let U : ℂ := mfderiv IT IB actualHopfRound z u
  let V : ℂ := mfderiv IT IB actualHopfRound z v
  unfold actualHopfFGAffinePulledCurvature
  exact (congrArg₂ (fun w q : ℂ =>
      actualHopfFGAffineBaseCurvature f g t (actualHopfRound (rotate k z)) w q)
    (hD u) (hD v)).trans
      (congrArg (fun b : HopfS2 => actualHopfFGAffineBaseCurvature f g t b U V)
        (actualHopfRound_rotation k z))

#print axioms actualHopfFGCovector_eval_contMDiff
#print axioms actualHopfFGClockCoeff_formula
#print axioms actualHopfFGClockExterior_eq_base_curvature
#print axioms actualHopfFGAffineBaseCurvature_alternating
#print axioms actualHopfFGAffinePulledCurvature_horizontal
#print axioms actualHopfFGAffinePulledCurvature_invariant

end CannasHarness.Chapter25ActualHopfNativeAffineCurvature
