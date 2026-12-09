import CannasHarness.CodexAIGCKahler

/-! Cannas da Silva Theorem 16.2, p.92 (PDF 100:b007–008).
The same affine path used in §13.3 is a smooth symplectic family
on a common complex manifold. If the endpoints are cohomologous,
its actual constant-class primitive at t is −t times a primitive
of ω₀−ω₁. The conclusion is reduced to the precise archived
Moser I statement (Theorem 7.2), as in the printed proof. No
unproved global Moser flow or compact-manifold analysis is assumed
implicitly; that theorem is an explicit separate premise. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000

noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch16Banyaga

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

def segment {k : ℕ} (a b : Form E M k) (t : ℝ) : Form E M k :=
  (1-t) • a + t • b

private theorem inChart_segment {k : ℕ} (a b : Form E M k) (t : ℝ) (p : M) :
    (segment a b t).inChart p = (1-t) • a.inChart p + t • b.inChart p := by
  funext y
  ext v
  rfl

private theorem inChart_smul {k : ℕ} (c : ℝ) (a : Form E M k) (p : M) :
    (c • a).inChart p = c • a.inChart p := by
  funext y
  ext v
  rfl

/-- The affine segment is jointly smooth in the real parameter and
native chart coefficients (the same affine formula used in §13.3). -/
theorem segment_smoothFamily {k : ℕ} (a b : Form E M k)
    (ha : a.IsSmooth) (hb : b.IsSmooth) (s : Set ℝ) :
    Form.IsSmoothFamily (segment a b) s := by
  intro p
  have ha' : ContDiffOn ℝ ∞ (fun z : ℝ × E => a.inChart p z.2)
      (s ×ˢ (chartAt E p).target) :=
    (ha p).comp contDiff_snd.contDiffOn (fun _ h => h.2)
  have hb' : ContDiffOn ℝ ∞ (fun z : ℝ × E => b.inChart p z.2)
      (s ×ˢ (chartAt E p).target) :=
    (hb p).comp contDiff_snd.contDiffOn (fun _ h => h.2)
  have hc : ContDiffOn ℝ ∞ (fun _ : ℝ × E => (1 : ℝ))
      (s ×ˢ (chartAt E p).target) := contDiffOn_const
  have H := ((hc.sub contDiff_fst.contDiffOn).smul ha').add (contDiff_fst.contDiffOn.smul hb')
  refine H.congr (fun z _ => ?_)
  rw [inChart_segment]
  rfl

/-- The actual constant class has an explicit smooth primitive valid
for every real t; cohomology is the native archived de Rham exactness
and no quotient is replaced by symbolic equality. -/
theorem segment_cohomologous_start {k : ℕ} (a b : Form E M (k + 1))
    (h : Form.Cohomologous a b) (t : ℝ) : Form.Cohomologous (segment a b t) a := by
  obtain ⟨α,hα,hD⟩ := h
  refine ⟨(-t) • α, ?_,?_⟩
  · intro p
    rw [inChart_smul]
    exact (hα p).const_smul (-t)
  · intro p y hy
    have hdiff : segment a b t - a = (-t) • (a-b) := by
      funext q
      ext v
      change (1-t) * (a q) v + t * (b q) v - (a q) v = (-t) * ((a q) v - (b q) v)
      ring
    rw [hdiff,inChart_smul,inChart_smul,extDerivWithin_smul (-t) _
      ((chartAt E p).open_target.uniqueDiffWithinAt hy)]
    change (-t) • (a-b).inChart p y = (-t) • _
    rw [hD p y hy]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Shared Kähler complex structure gives the nondegenerate closed
affine path in the printed proof, with no assumption of convexity of
arbitrary symplectic forms. Positivity is tested on (u,Ju). -/
theorem compatible_segment_isSymplectic (J : AlmostComplexStructure E M)
    (w₀ w₁ : SymplecticForm E M) (h₀ : J.IsCompatible w₀) (h₁ : J.IsCompatible w₁)
    (t : ℝ) (ht : t ∈ timeInterval) : (segment w₀.form w₁.form t).IsSymplectic := by
  have hA := w₀.isSymplectic.1
  have hB := w₁.isSymplectic.1
  refine ⟨?_,?_,?_⟩
  · intro p
    rw [inChart_segment]
    exact ((hA p).const_smul (1-t)).add ((hB p).const_smul t)
  · intro p y hy
    let U := (chartAt E p).target
    have hd := (chartAt E p).open_target.uniqueDiffWithinAt (𝕜 := ℝ) hy
    have ha : DifferentiableWithinAt ℝ ((1-t) • w₀.form.inChart p) U y :=
      ((hA p).const_smul (1-t)).differentiableOn (by simp) y hy
    have hb : DifferentiableWithinAt ℝ (t • w₁.form.inChart p) U y :=
      ((hB p).const_smul t).differentiableOn (by simp) y hy
    rw [inChart_segment, extDerivWithin_add hd ha hb,
      extDerivWithin_smul (1-t) _ hd, extDerivWithin_smul t _ hd,
      w₀.isSymplectic.2.1 p y hy, w₁.isSymplectic.2.1 p y hy]
    simp
  · obtain ⟨g₀,hg₀⟩ := h₀
    obtain ⟨g₁,hg₁⟩ := h₁
    intro p u hu
    by_contra hne
    let a := (g₀.metric p).bilinear u u
    let b := (g₁.metric p).bilinear u u
    have ha : 0 < a := (g₀.metric p).positive u hne
    have hb : 0 < b := (g₁.metric p).positive u hne
    have hz := hu (J.endomorphism p u)
    change (1-t) * Form.eval₂ w₀.form p u (J.endomorphism p u) +
      t * Form.eval₂ w₁.form p u (J.endomorphism p u) = 0 at hz
    rw [← hg₀ p u u,← hg₁ p u u] at hz
    change (1-t) * a + t*b = 0 at hz
    by_cases ht0 : t = 0
    · simp only [ht0,sub_zero,one_mul,zero_mul,add_zero] at hz
      exact ha.ne' hz
    · have htP : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hl : 0 ≤ (1-t) * a := mul_nonneg (sub_nonneg.mpr ht.2) ha.le
      exact (lt_of_lt_of_le (mul_pos htP hb) (le_add_of_nonneg_left hl)).ne' hz

/-- The book's hypotheses imply the full native constant-de Rham-class
isotopy of the form family. The diffeomorphism itself is a logically
distinct global flow step. -/
theorem banyaga_formsIsotopic (J : AlmostComplexStructure E M)
    (w₀ w₁ : SymplecticForm E M) (h₀ : IsKahler J w₀) (h₁ : IsKahler J w₁)
    (h : Form.Cohomologous w₀.form w₁.form) : FormsIsotopic w₀ w₁ := by
  refine ⟨segment w₀.form w₁.form,by simp [segment],by simp [segment],?_,?_⟩
  · exact segment_smoothFamily _ _ w₀.isSymplectic.1 w₁.isSymplectic.1 timeInterval
  · intro t ht
    exact ⟨compatible_segment_isSymplectic J w₀ w₁ h₀.compatible h₁.compatible t ht,
      segment_cohomologous_start _ _ h t⟩

variable [CompactSpace M]

/-- The reduction to the exact Moser I proposition cited in the book.
An accepted endpoint of this conditional theorem is not an
unconditional proof of Theorem 16.2 while Moser I remains open. -/
theorem banyaga_of_moserLinear (J : AlmostComplexStructure E M)
    (w₀ w₁ : SymplecticForm E M) (hm : moserLinearStatement w₀ w₁) :
    banyagaStatement J w₀ w₁ := by
  intro h₀ h₁ h
  obtain ⟨ρ,hρ⟩ := hm h (compatible_segment_isSymplectic J w₀ w₁ h₀.compatible h₁.compatible)
  have h1 : (1 : ℝ) ∈ timeInterval := ⟨zero_le_one,le_rfl⟩
  refine ⟨ρ.atTime 1,?_⟩
  have he := hρ 1 h1
  change Form.pullback (ρ.atTime 1) w₁.form = w₀.form
  simpa using he

end CannasHarness.Smooth.Ch16Banyaga
