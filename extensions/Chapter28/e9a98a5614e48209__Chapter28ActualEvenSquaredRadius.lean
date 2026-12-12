import CannasHarness.Chapter28ActualClosedStripHadamard
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology
open scoped ContDiff
namespace CannasHarness.Chapter28ActualEvenSquaredRadius
open CannasHarness.Chapter28ActualClosedStripHadamard

variable {P V:Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def squaredRadiusBox (C:Set P) (r:ℝ) : Set (P×ℝ) := C×ˢIcc 0 (r^2)

def actualSquareRootRead (x:P×ℝ) : P×ℝ := (x.1,Real.sqrt x.2)

def actualEvenSquareRead (g:P×ℝ→V) : P×ℝ→V := g∘actualSquareRootRead

def actualEvenSquareLiftJet (C:Set P) (r:ℝ) (g:P×ℝ→V) (x:P×ℝ) : (P×ℝ)→L[ℝ]V :=
  (fderivWithin ℝ g (signedRadiusBox C r) x).comp
    ((ContinuousLinearMap.inl ℝ P ℝ).comp (ContinuousLinearMap.fst ℝ P ℝ)) +
  (ContinuousLinearMap.snd ℝ P ℝ).smulRight
    ((1/2:ℝ)•actualMeridianDivision C r (meridianJet C r g) x)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem actualSquareRootRead_mapsTo (C:Set P) (r:ℝ) (hr:0<r) :
    MapsTo actualSquareRootRead (squaredRadiusBox C r) (signedRadiusBox C r) := by
  rintro ⟨p,s⟩ ⟨hp,hs⟩
  exact ⟨hp,(neg_nonpos.mpr hr.le).trans (Real.sqrt_nonneg _),(Real.sqrt_le_left hr.le).mpr hs.2⟩

omit [NormedSpace ℝ P] in
private theorem squaredRadiusBox_interior_nonempty (C:Set P) (r:ℝ) (hr:0<r)
    (hC:(interior C).Nonempty) : (interior (squaredRadiusBox C r)).Nonempty := by
  obtain ⟨p,hp⟩ := hC
  have hh : 0<r^2 := pow_pos hr 2
  rw [squaredRadiusBox,interior_prod_eq,interior_Icc]
  exact ⟨(p,r^2/2),hp,half_pos hh,half_lt_self hh⟩

omit [NormedSpace ℝ P] [NormedSpace ℝ V] in
theorem actualEvenSquareRead_continuousOn (C:Set P) (r:ℝ) (hr:0<r)
    (g:P×ℝ→V) (hg:ContinuousOn g (signedRadiusBox C r)) :
    ContinuousOn (actualEvenSquareRead g) (squaredRadiusBox C r) :=
  hg.comp (continuous_fst.prodMk (Real.continuous_sqrt.comp continuous_snd)).continuousOn
    (actualSquareRootRead_mapsTo C r hr)

/-- The finite derivative over the squared radius is supplied by
the genuine second meridian jet, integrated along the real ray.
It is smooth and even on the original parameter box. -/
theorem actualEvenSquareLiftJet_smooth_even (C:Set P) (r:ℝ) (hr:0<r)
    (hCl:IsClosed C) (hCv:Convex ℝ C) (hInt:(interior C).Nonempty)
    (g:P×ℝ→V) (hg:ContDiffOn ℝ ∞ g (signedRadiusBox C r))
    (hEven:∀x∈signedRadiusBox C r,g (x.1,-x.2)=g x) :
    ContDiffOn ℝ ∞ (actualEvenSquareLiftJet C r g) (signedRadiusBox C r) ∧
      ∀x∈signedRadiusBox C r,actualEvenSquareLiftJet C r g (x.1,-x.2)=actualEvenSquareLiftJet C r g x := by
  let D := signedRadiusBox C r
  have hD := uniqueDiffOn_convex (hCv.prod (convex_Icc (-r) r))
    (by
      obtain ⟨p,hp⟩ := hInt
      rw [interior_prod_eq,interior_Icc]
      exact ⟨(p,0),hp,neg_lt_zero.mpr hr,hr⟩)
  let L : (P×ℝ)→L[ℝ](P×ℝ) := (ContinuousLinearMap.inl ℝ P ℝ).comp (ContinuousLinearMap.fst ℝ P ℝ)
  let C₁ := (ContinuousLinearMap.compL ℝ (P×ℝ) (P×ℝ) V).flip L
  let C₂ := ContinuousLinearMap.smulRightL ℝ (P×ℝ) V (ContinuousLinearMap.snd ℝ P ℝ)
  have hDg := actualMeridianJet_smooth C r hr hCv hInt g hg
  have hS := actualMeridianDivision_smooth C r hr hCl hCv hInt (meridianJet C r g) hDg
  have hP (x:P×ℝ) (hx:x∈D) : meridianJet C r g (x.1,-x.2)= -meridianJet C r g x := by
    simpa only [neg_smul,one_smul] using actualMeridianJet_reflection C r hr hCv hInt g hg 1
      (fun q hq↦by simpa only [one_smul] using hEven q hq) x hx
  constructor
  · exact (C₁.contDiff.comp_contDiffOn (hg.fderivWithin hD (by simp))).add
      (C₂.contDiff.comp_contDiffOn (hS.const_smul (1/2:ℝ)))
  · intro x hx
    apply ContinuousLinearMap.ext
    intro v
    have he := actualMeridianFullJet_reflection C r hr hCv hInt g hg 1
      (fun q hq↦by simpa only [one_smul] using hEven q hq) x hx (v.1,0)
    change fderivWithin ℝ g D (x.1,-x.2) (v.1,-(0:ℝ))=
      (1:ℝ)•fderivWithin ℝ g D x (v.1,0) at he
    rw [neg_zero,one_smul] at he
    change fderivWithin ℝ g D (x.1,-x.2) (v.1,0)+v.2•((1/2:ℝ)•
        actualMeridianDivision C r (meridianJet C r g) (x.1,-x.2))=
      fderivWithin ℝ g D x (v.1,0)+v.2•((1/2:ℝ)•actualMeridianDivision C r (meridianJet C r g) x)
    rw [he,actualMeridianDivision_even_of_odd C r hr hCv hInt _ hDg hP x hx]

variable [CompleteSpace V]

/-- The genuine full Fréchet derivative at positive radii, with
the apparent square-root singularity removed algebraically. -/
theorem actualEvenSquareRead_hasFDerivAt_interior (C:Set P) (r:ℝ) (hr:0<r)
    (hCv:Convex ℝ C) (hInt:(interior C).Nonempty)
    (g:P×ℝ→V) (hg:ContDiffOn ℝ ∞ g (signedRadiusBox C r))
    (hEven:∀x∈signedRadiusBox C r,g (x.1,-x.2)=g x)
    (x:P×ℝ) (hx:x∈interior (squaredRadiusBox C r)) :
    HasFDerivAt (actualEvenSquareRead g) (actualEvenSquareLiftJet C r g (actualSquareRootRead x)) x := by
  let D := signedRadiusBox C r
  let y := actualSquareRootRead x
  have hx' : x.1∈interior C ∧ x.2∈Ioo 0 (r^2) := by
    change x∈interior C×ˢIoo 0 (r^2)
    simpa only [squaredRadiusBox,interior_prod_eq,interior_Icc] using hx
  have hy : y∈interior D := by
    change (x.1,Real.sqrt x.2)∈interior (signedRadiusBox C r)
    rw [signedRadiusBox,interior_prod_eq,interior_Icc]
    exact ⟨hx'.1,(neg_lt_zero.mpr hr).trans_le (Real.sqrt_nonneg _),(Real.sqrt_lt' hr).mpr hx'.2.2⟩
  have hyD : y∈D := interior_subset hy
  have hs (t:ℝ) (ht:t=0) : meridianJet C r g (y.1,t)=0 := by
    subst t
    have h0 : (y.1,(0:ℝ))∈D := ⟨hyD.1,neg_nonpos.mpr hr.le,hr.le⟩
    have hn := actualMeridianJet_reflection C r hr hCv hInt g hg 1
      (fun q hq↦by simpa only [one_smul] using hEven q hq) (y.1,0) h0
    have hh : meridianJet C r g (y.1,0)= -meridianJet C r g (y.1,0) := by
      simpa only [neg_zero,neg_smul,one_smul] using hn
    have hh' : (2:ℝ)•meridianJet C r g (y.1,0)=0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hh
    exact (smul_eq_zero.mp hh').resolve_left (by norm_num)
  let F := fderivWithin ℝ g D y
  let a := Real.sqrt x.2
  let k : ℝ := 1/(2*a)
  let w := actualMeridianDivision C r (meridianJet C r g) y
  have ha : 0<a := Real.sqrt_pos.2 hx'.2.1
  have hJ : F (0,1)=a•w := by
    have hh := actualMeridianDivision_factor C r hr hCv hInt (meridianJet C r g)
      (actualMeridianJet_smooth C r hr hCv hInt g hg) y hyD
    rw [hs 0 rfl,sub_zero] at hh
    exact hh
  have hG : HasFDerivAt g F y :=
    ((hg y hyD).differentiableWithinAt (by simp)).hasFDerivWithinAt.hasFDerivAt
      (mem_interior_iff_mem_nhds.mp hy)
  have hFst : HasFDerivAt (@Prod.fst P ℝ) (ContinuousLinearMap.fst ℝ P ℝ) x := hasFDerivAt_fst
  have hSnd : HasFDerivAt (@Prod.snd P ℝ) (ContinuousLinearMap.snd ℝ P ℝ) x := hasFDerivAt_snd
  have hSq : HasFDerivAt actualSquareRootRead
      ((ContinuousLinearMap.fst ℝ P ℝ).prod (k•ContinuousLinearMap.snd ℝ P ℝ)) x :=
    hFst.prodMk (hSnd.sqrt hx'.2.1.ne')
  apply (hG.comp x hSq).congr_fderiv
  apply ContinuousLinearMap.ext
  rintro ⟨u,v⟩
  change F (u,k*v)=F (u,0)+v•((1/2:ℝ)•w)
  have hAdd : (u,k*v)=(u,0)+(k*v)•((0:P),(1:ℝ)) := by ext <;> simp
  have hk : (k*v)*a=v*(1/2) := by
    dsimp only [k]
    field_simp [ha.ne']
  rw [hAdd,map_add,map_smul,hJ,smul_smul,smul_smul,hk]

/-- Compatibility across zero is proved by the closed convex
extension of the interior derivative, using continuity of the
explicit derivative field. No extension to negative squares is
claimed. -/
theorem actualEvenSquareRead_hasFDerivWithinAt (C:Set P) (r:ℝ) (hr:0<r)
    (hCl:IsClosed C) (hCv:Convex ℝ C) (hInt:(interior C).Nonempty)
    (g:P×ℝ→V) (hg:ContDiffOn ℝ ∞ g (signedRadiusBox C r))
    (hEven:∀x∈signedRadiusBox C r,g (x.1,-x.2)=g x)
    (x:P×ℝ) (hx:x∈squaredRadiusBox C r) :
    HasFDerivWithinAt (actualEvenSquareRead g)
      (actualEvenSquareLiftJet C r g (actualSquareRootRead x)) (squaredRadiusBox C r) x := by
  let Q := squaredRadiusBox C r
  let S := interior Q
  let f := actualEvenSquareRead g
  let L := actualEvenSquareRead (actualEvenSquareLiftJet C r g)
  have hQ : Convex ℝ Q := hCv.prod (convex_Icc _ _)
  have hQc : IsClosed Q := hCl.prod isClosed_Icc
  have hSQ : closure S=Q := by
    change closure (interior Q)=Q
    rw [hQ.closure_interior_eq_closure_of_nonempty_interior (squaredRadiusBox_interior_nonempty C r hr hInt),
      hQc.closure_eq]
  have hf : ContinuousOn f Q := actualEvenSquareRead_continuousOn C r hr g hg.continuousOn
  have hL : ContinuousOn L Q := actualEvenSquareRead_continuousOn C r hr _
    (actualEvenSquareLiftJet_smooth_even C r hr hCl hCv hInt g hg hEven).1.continuousOn
  have hd (p:P×ℝ) (hp:p∈S) : HasFDerivAt f (L p) p :=
    actualEvenSquareRead_hasFDerivAt_interior C r hr hCv hInt g hg hEven p hp
  have hc (p:P×ℝ) (hp:p∈closure S) : ContinuousWithinAt f S p :=
    (hf p (hSQ ▸ hp)).mono interior_subset
  have hE : (fun p↦fderiv ℝ f p)=ᶠ[𝓝[S] x] L := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (hd p hp).fderiv
  have hLim : Tendsto (fun p↦fderiv ℝ f p) (𝓝[S] x) (𝓝 (L x)) :=
    ((hL x hx).mono interior_subset).congr' hE.symm
  have h := hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun p hp↦(hd p hp).differentiableAt.differentiableWithinAt)
    hQ.interior isOpen_interior hc hLim
  rwa [hSQ] at h

theorem actualEvenSquareRead_smooth_nat (C:Set P) (r:ℝ) (hr:0<r)
    (hCl:IsClosed C) (hCv:Convex ℝ C) (hInt:(interior C).Nonempty) (n:ℕ) :
    ∀(V:Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (g:P×ℝ→V),
      ContDiffOn ℝ ∞ g (signedRadiusBox C r) →
      (∀x∈signedRadiusBox C r,g (x.1,-x.2)=g x) →
      ContDiffOn ℝ n (actualEvenSquareRead g) (squaredRadiusBox C r) := by
  induction n with
  | zero =>
    intro V _ _ _ g hg _
    exact contDiffOn_zero.mpr (actualEvenSquareRead_continuousOn C r hr g hg.continuousOn)
  | succ n ih =>
    intro V _ _ _ g hg hEven
    have hQ := uniqueDiffOn_convex (hCv.prod (convex_Icc (0:ℝ) (r^2)))
      (squaredRadiusBox_interior_nonempty C r hr hInt)
    obtain ⟨hK,hKe⟩ := actualEvenSquareLiftJet_smooth_even C r hr hCl hCv hInt g hg hEven
    have hN := ih ((P×ℝ)→L[ℝ]V) _ hK hKe
    change ContDiffOn ℝ ((n:ℕ∞ω)+1) (actualEvenSquareRead g) (squaredRadiusBox C r)
    exact (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hQ).mpr
      ⟨by simp,_,hN,actualEvenSquareRead_hasFDerivWithinAt C r hr hCl hCv hInt g hg hEven⟩

/-- Actual even-to-square smoothness to all orders on the closed
nonnegative side, jointly in all parameters. -/
theorem actualEvenSquareRead_smooth (C:Set P) (r:ℝ) (hr:0<r)
    (hCl:IsClosed C) (hCv:Convex ℝ C) (hInt:(interior C).Nonempty)
    (g:P×ℝ→V) (hg:ContDiffOn ℝ ∞ g (signedRadiusBox C r))
    (hEven:∀x∈signedRadiusBox C r,g (x.1,-x.2)=g x) :
    ContDiffOn ℝ ∞ (actualEvenSquareRead g) (squaredRadiusBox C r) :=
  contDiffOn_infty.mpr fun n↦actualEvenSquareRead_smooth_nat C r hr hCl hCv hInt n V g hg hEven

#print axioms actualEvenSquareLiftJet_smooth_even
#print axioms actualEvenSquareRead_hasFDerivWithinAt
#print axioms actualEvenSquareRead_smooth
end CannasHarness.Chapter28ActualEvenSquaredRadius
