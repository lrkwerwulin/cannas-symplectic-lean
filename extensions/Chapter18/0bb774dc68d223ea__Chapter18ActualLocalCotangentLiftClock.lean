import CannasHarness.Chapter18ActualCotangentClockHamiltonian
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.NormNum

/-! Differentiate the genuinely lifted clock of a given local flow on
the cotangent chart. The covector factor uses the differential of the
actual inverse. Mixed derivatives identify the generator rather than
requiring a formal differentiability supplier for the cotangent action. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
noncomputable section
open Set Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace CannasHarness.Smooth.Ch18ActualCotangentLift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem pair_hasDerivAt {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : ℝ → E} {g : ℝ → E'} {df : E} {dg : E'} {t : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun s => (f s,g s)) (df,dg) t := by
  simpa using (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt

def spatial (F : ℝ × E → E) (z : ℝ × E) : E →L[ℝ] E :=
  (fderiv ℝ F z).comp (inr ℝ ℝ E)

def temporal (F : ℝ × E → E) (z : ℝ × E) : E :=
  fderiv ℝ F z (1,0)

def markedClockMap (F : ℝ × E → E) (z : ℝ × E) : ℝ × E :=
  (z.1,F z)

def liftedCotangentClock (F G : ℝ × E → E) (z : Phase E) (t : ℝ) : Phase E :=
  (F (t,z.1),z.2.comp (spatial G (t,F (t,z.1))))

theorem spatial_hasFDerivAt_slice {F : ℝ × E → E} {t : ℝ} {x : E}
    (hf : DifferentiableAt ℝ F (t,x)) :
    HasFDerivAt (fun y : E => F (t,y)) (spatial F (t,x)) x := by
  have hi : HasFDerivAt (fun y : E => (t,y)) (inr ℝ ℝ E) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  exact hf.hasFDerivAt.comp x hi

theorem temporal_hasDerivAt_slice {F : ℝ × E → E} {t : ℝ} {x : E}
    (hf : DifferentiableAt ℝ F (t,x)) :
    HasDerivAt (fun s : ℝ => F (s,x)) (temporal F (t,x)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t (pair_hasDerivAt (hasDerivAt_id t) (hasDerivAt_const t x))

private theorem diffAt_on_clock {F : ℝ × E → E} {U : Set (ℝ × E)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 F U) {z : ℝ × E} (hz : z ∈ U) : DifferentiableAt ℝ F z :=
  ((hf z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)

private theorem diffAt_fderiv_clock {F : ℝ × E → E} {z : ℝ × E}
    (hF : ContDiffAt ℝ 2 F z) : DifferentiableAt ℝ (fderiv ℝ F) z :=
  (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

omit [NormedSpace ℝ E] in
private theorem eventually_spatial_in {U : Set (ℝ × E)} (hU : IsOpen U) {t : ℝ}
    {x : E} (hx : (t,x) ∈ U) : ∀ᶠ y : E in 𝓝 x, (t,y) ∈ U := by
  have hc : ContinuousAt (fun y : E => (t,y)) x :=
    (continuous_const.prodMk continuous_id).continuousAt
  exact hc.tendsto.eventually (hU.mem_nhds hx)

/-- The actual mixed derivative: no assumed second-jet or supplied derivative
of the base field. Here X is recovered from the genuine initial velocity on
a neighborhood, and the two Fréchet slots are exchanged by C² symmetry. -/
theorem spatial_deriv_eq_base_fderiv {F : ℝ × E → E} {X : E → E}
    {U : Set (ℝ × E)} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) {x : E}
    (hx : ((0 : ℝ),x) ∈ U)
    (hgen : ∀ y : E, ((0 : ℝ),y) ∈ U → HasDerivAt (fun s => F (s,y)) (X y) 0) :
    DifferentiableAt ℝ X x ∧
    HasDerivAt (fun s => spatial F (s,x)) (fderiv ℝ X x) 0 := by
  have hFc := (hF (0,x) hx).contDiffAt (hU.mem_nhds hx)
  have hD := (diffAt_fderiv_clock hFc).hasFDerivAt
  let H := fderiv ℝ (fderiv ℝ F) (0,x)
  let w : ℝ × E := (1,0)
  let I := inr ℝ ℝ E
  have ht : HasDerivAt (fun s : ℝ => (s,x)) w 0 :=
    pair_hasDerivAt (hasDerivAt_id 0) (hasDerivAt_const 0 x)
  have hA0 : HasDerivAt (fun s => fderiv ℝ F (s,x)) (H w) 0 :=
    hD.comp_hasDerivAt 0 ht
  have hA : HasDerivAt (fun s => spatial F (s,x)) ((H w).comp I) 0 := by
    simpa only [spatial, ContinuousLinearMap.comp_zero, add_zero] using
      hA0.clm_comp (hasDerivAt_const 0 I)
  have hy : HasFDerivAt (fun y : E => (0,y)) I x :=
    (hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id x)
  have hDX0 := (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp x (hD.comp x hy)
  have hXeq : X =ᶠ[𝓝 x] fun y => fderiv ℝ F (0,y) w := by
    filter_upwards [eventually_spatial_in hU hx] with y hy'
    exact (hgen y hy').deriv.symm.trans
      (temporal_hasDerivAt_slice (diffAt_on_clock hU hF hy')).deriv
  have hDX := hDX0.congr_of_eventuallyEq hXeq
  refine ⟨hDX.differentiableAt,hA.congr_deriv ?_⟩
  rw [hDX.fderiv]
  ext v
  have hsym := hFc.isSymmSndFDerivAt (by simp)
  exact hsym.eq w (0,v)

/-- Differentiating the genuine identity of the fixed-time inverse at
a spatial point gives the same two native derivative factors. -/
theorem actual_inverse_spatial_comp {F G : ℝ × E → E} {U V : Set (ℝ × E)}
    (hU : IsOpen U) (hV : IsOpen V) (hF : ContDiffOn ℝ 2 F U) (hG : ContDiffOn ℝ 2 G V)
    (hmap : MapsTo (markedClockMap F) U V)
    (hinv : ∀ z ∈ U, G (markedClockMap F z) = z.2)
    {t : ℝ} {x : E} (hx : (t,x) ∈ U) :
    (spatial G (t,F (t,x))).comp (spatial F (t,x)) = ContinuousLinearMap.id ℝ E := by
  have hF' := spatial_hasFDerivAt_slice (diffAt_on_clock hU hF hx)
  have hG' := spatial_hasFDerivAt_slice (diffAt_on_clock hV hG (hmap hx))
  have hL := hG'.comp x hF'
  have he : (fun y => G (t,F (t,y))) =ᶠ[𝓝 x] id := by
    filter_upwards [eventually_spatial_in hU hx] with y hy
    exact hinv (t,y) hy
  have hR := (hasFDerivAt_id (𝕜 := ℝ) x).congr_of_eventuallyEq he
  exact hL.fderiv.symm.trans hR.fderiv

theorem initial_spatial_eq_id {F : ℝ × E → E} {U : Set (ℝ × E)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) {x : E} (hx : ((0 : ℝ),x) ∈ U)
    (hinit : ∀ y : E, ((0 : ℝ),y) ∈ U → F (0,y) = y) :
    spatial F (0,x) = ContinuousLinearMap.id ℝ E := by
  have hL := spatial_hasFDerivAt_slice (diffAt_on_clock hU hF hx)
  have he : (fun y => F (0,y)) =ᶠ[𝓝 x] id := by
    filter_upwards [eventually_spatial_in hU hx] with y hy
    exact hinit y hy
  have hR := (hasFDerivAt_id (𝕜 := ℝ) x).congr_of_eventuallyEq he
  exact hL.fderiv.symm.trans hR.fderiv

/-- The actual Hamiltonian lift of any given native local C² flow and
its inverse, on the cotangent chart. The zero-time derivative is
derived for all covectors, including nonzero momentum, not supplied. -/
theorem actual_local_lift_generator {F G : ℝ × E → E} {X : E → E}
    {U V : Set (ℝ × E)}
    (hU : IsOpen U) (hV : IsOpen V) (hF : ContDiffOn ℝ 2 F U) (hG : ContDiffOn ℝ 2 G V)
    (hmap : MapsTo (markedClockMap F) U V)
    (hinv : ∀ z ∈ U, G (markedClockMap F z) = z.2)
    (hinit : ∀ y : E, ((0 : ℝ),y) ∈ U → F (0,y) = y)
    (hgen : ∀ y : E, ((0 : ℝ),y) ∈ U → HasDerivAt (fun s => F (s,y)) (X y) 0)
    (x : E) (p : Fiber E) (hx : ((0 : ℝ),x) ∈ U) :
    DifferentiableAt ℝ X x ∧
      liftedCotangentClock F G (x,p) 0 = (x,p) ∧
      HasDerivAt (liftedCotangentClock F G (x,p)) (bookLiftVector X (x,p)) 0 := by
  let A := fun s : ℝ => spatial F (s,x)
  let B := fun s : ℝ => spatial G (s,F (s,x))
  let μ := fun s : ℝ => p.comp (B s)
  obtain ⟨hX,hA⟩ := spatial_deriv_eq_base_fderiv hU hF hx hgen
  have ha : A 0 = ContinuousLinearMap.id ℝ E := initial_spatial_eq_id hU hF hx hinit
  have hBcomp : ∀ t : ℝ, (t,x) ∈ U → (B t).comp (A t) = ContinuousLinearMap.id ℝ E :=
    fun _ ht => actual_inverse_spatial_comp hU hV hF hG hmap hinv ht
  have hb : B 0 = ContinuousLinearMap.id ℝ E := by
    simpa only [ha, ContinuousLinearMap.comp_id] using hBcomp 0 hx
  have hm : μ 0 = p := by simp only [μ,hb,ContinuousLinearMap.comp_id]
  have hbase := hgen x hx
  have hGcent := (hG _ (hmap hx)).contDiffAt (hV.mem_nhds (hmap hx))
  have hB : DifferentiableAt ℝ B 0 := by
    have hline := (pair_hasDerivAt (hasDerivAt_id 0) hbase).differentiableAt
    have hComp := (diffAt_fderiv_clock hGcent).comp 0 hline
    exact hComp.clm_comp (differentiableAt_const (c := inr ℝ ℝ E))
  have hμ : DifferentiableAt ℝ μ 0 :=
    (differentiableAt_const (c := p) : DifferentiableAt ℝ (fun _ : ℝ => p) 0).clm_comp hB
  have htime : ∀ᶠ s : ℝ in 𝓝 0, (s,x) ∈ U := by
    have hc : ContinuousAt (fun s : ℝ => (s,x)) 0 :=
      (continuous_id.prodMk continuous_const).continuousAt
    exact hc.tendsto.eventually (hU.mem_nhds hx)
  have hpair : (fun s => (μ s).comp (A s)) =ᶠ[𝓝 0] fun _ => p := by
    filter_upwards [htime] with s hs
    ext v
    change p ((B s).comp (A s) v) = p v
    rw [hBcomp s hs]
    rfl
  have hdp := (hμ.hasDerivAt.clm_comp hA).deriv.symm.trans
    (((hasDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq hpair).deriv)
  have he : deriv μ 0 = -p.comp (fderiv ℝ X x) := by
    apply eq_neg_of_add_eq_zero_left
    change (deriv μ 0).comp (spatial F (0,x)) + (μ 0).comp (fderiv ℝ X x) = 0 at hdp
    rw [show spatial F (0,x) = ContinuousLinearMap.id ℝ E from ha,
      hm, ContinuousLinearMap.comp_id] at hdp
    exact hdp
  refine ⟨hX,Prod.ext (hinit x hx) hm,?_⟩
  exact pair_hasDerivAt hbase (hμ.hasDerivAt.congr_deriv he)

theorem actual_local_lift_signed_hamiltonian {F G : ℝ × E → E} {X : E → E}
    {U V : Set (ℝ × E)}
    (hU : IsOpen U) (hV : IsOpen V) (hF : ContDiffOn ℝ 2 F U) (hG : ContDiffOn ℝ 2 G V)
    (hmap : MapsTo (markedClockMap F) U V)
    (hinv : ∀ z ∈ U, G (markedClockMap F z) = z.2)
    (hinit : ∀ y : E, ((0 : ℝ),y) ∈ U → F (0,y) = y)
    (hgen : ∀ y : E, ((0 : ℝ),y) ∈ U → HasDerivAt (fun s => F (s,y)) (X y) 0)
    (x : E) (p : Fiber E) (hx : ((0 : ℝ),x) ∈ U) :
    let Xsharp := deriv (liftedCotangentClock F G (x,p)) 0
    bookLiftHamiltonian X (x,p) = bookTautological (x,p) Xsharp ∧
      ∀ u : Phase E, bookCanonical Xsharp u = fderiv ℝ (bookLiftHamiltonian X) (x,p) u := by
  obtain ⟨hX,_,h⟩ := actual_local_lift_generator hU hV hF hG hmap hinv hinit hgen x p hx
  dsimp only
  rw [h.deriv]
  exact ⟨bookLiftHamiltonian_eq_tautological X (x,p), bookLiftVector_actual_hamiltonian hX⟩

#print axioms spatial_hasFDerivAt_slice
#print axioms temporal_hasDerivAt_slice
#print axioms spatial_deriv_eq_base_fderiv
#print axioms actual_inverse_spatial_comp
#print axioms initial_spatial_eq_id
#print axioms actual_local_lift_generator
#print axioms actual_local_lift_signed_hamiltonian
end CannasHarness.Smooth.Ch18ActualCotangentLift
