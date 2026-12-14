import CannasHarness.HW03ActualNativeExactLiouvilleSmooth
import CannasHarness.HW03ActualNativeLiouvilleModelUniqueness
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Convex.PathConnected

/-! Actual native time differentiation and the original Liouville
symmetry. Time is restricted to genuine connected common domains of
the two locally defined trajectories. No completeness is stipulated. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Bundle Metric
open scoped ContDiff Manifold Topology NNReal

namespace CannasHarness.Smooth.HW03ActualExactLiouville

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "DG" => (M ≃ₘ⟮IE,IE⟯ M)

def bookTimeDerivative (v : E) : ℝ →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight v

theorem bookTimeDerivative_comp (L : E →L[ℝ] E) (v : E) :
    L.comp (bookTimeDerivative v) = bookTimeDerivative (L v) := by
  apply ContinuousLinearMap.ext
  intro t
  simp [bookTimeDerivative]

/-- A literal integral curve on the marked time set, expressed by
the original manifold derivative at each admitted time. -/
def BookIntegralOn (V : (x : M) → TangentSpace IE x) (γ : ℝ → M) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, HasMFDerivAt IR IE γ t (bookTimeDerivative (E := E) (V (γ t)))

theorem bookIntegral_pushforward
    (V : (x : M) → TangentSpace IE x) (g : DG)
    (hg : ∀ x, mfderiv IE IE g x (V x) = V (g x))
    (γ : ℝ → M) (J : Set ℝ) (hγ : BookIntegralOn V γ J) :
    BookIntegralOn V ((g : M → M) ∘ γ) J := by
  intro t ht
  have h := (g.contMDiff (γ t)).mdifferentiableAt (by simp)
  have H := h.hasMFDerivAt.comp t (hγ t ht)
  change HasMFDerivAt IR IE ((g : M → M) ∘ γ) t
    ((mfderiv IE IE g (γ t)).comp (bookTimeDerivative (E := E) (V (γ t)))) at H
  have hcomp :
      (mfderiv IE IE g (γ t) : E →L[ℝ] E).comp (bookTimeDerivative (E := E) (V (γ t))) =
        bookTimeDerivative (E := E) (V (g (γ t))) :=
    (bookTimeDerivative_comp (E := E) (mfderiv IE IE g (γ t)) (V (γ t))).trans
      (congrArg (fun w : E => bookTimeDerivative (E := E) w) (hg (γ t)))
  exact hcomp ▸ H

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem bookIntegral_readout_derivative
    (V : (x : M) → TangentSpace IE x) (γ : ℝ → M) (J : Set ℝ)
    (hγ : BookIntegralOn V γ J) (a : M) (t : ℝ) (ht : t ∈ J)
    (ha : γ t ∈ (chartAt E a).source) :
    HasDerivAt ((chartAt E a) ∘ γ) (bookReadout V a ((chartAt E a) (γ t))) t := by
  let e := chartAt E a
  have hh := ((mdifferentiable_chart (I := IE) a).mdifferentiableAt ha).hasMFDerivAt.comp t (hγ t ht)
  have hf := hh.hasFDerivAt
  have hd := hf.hasDerivAt
  let L : E →L[ℝ] E := mfderiv IE IE e (γ t)
  let v : E := V (γ t)
  have hC : (L.comp (bookTimeDerivative (E := E) v)) 1 = L v := by
    change L ((1 : ℝ) • v) = L v
    rw [one_smul]
  change HasDerivAt (e ∘ γ) ((L.comp (bookTimeDerivative (E := E) v)) 1) t at hd
  have hd' : HasDerivAt (e ∘ γ) (mfderiv IE IE e (γ t) (V (γ t))) t := hC ▸ hd
  change HasDerivAt (e ∘ γ) (mfderiv IE IE e (e.symm (e (γ t))) (V (e.symm (e (γ t))))) t
  rwa [e.left_inv ha]

/-- Exact finite-time local equality for actual native trajectories:
the shrinking is made in their common original chart, not in a
global coordinate surrogate. -/
theorem bookIntegral_eventuallyEq
    (V : (x : M) → TangentSpace IE x)
    (hV : ∀ a, ContDiffOn ℝ 1 (bookReadout V a) (chartAt E a).target)
    (γ η : ℝ → M) (J : Set ℝ) (hJ : IsOpen J)
    (hγ : BookIntegralOn V γ J) (hη : BookIntegralOn V η J)
    (t : ℝ) (ht : t ∈ J) (heq : γ t = η t) :
    γ =ᶠ[𝓝 t] η := by
  let a := γ t
  let e := chartAt E a
  have hxs : γ t ∈ e.source := mem_chart_source E a
  have hys : η t ∈ e.source := heq ▸ hxs
  have hy : e (γ t) ∈ e.target := e.map_source hxs
  have hD := ((hV a) (e (γ t)) hy).contDiffAt (e.open_target.mem_nhds hy)
  obtain ⟨K,U,hU,hK⟩ := (hD.hasStrictFDerivAt (by simp)).exists_lipschitzOnWith
  have hx := (hγ t ht).continuousAt
  have hy' := (hη t ht).continuousAt
  have hex : ContinuousAt (e ∘ γ) t :=
    (e.continuousOn.continuousAt (e.open_source.mem_nhds hxs)).comp hx
  have hey : ContinuousAt (e ∘ η) t :=
    (e.continuousOn.continuousAt (e.open_source.mem_nhds hys)).comp hy'
  have hU' : U ∈ 𝓝 (e (η t)) := by simpa only [← heq] using hU
  have hdata : ∀ᶠ s in 𝓝 t, s ∈ J ∧ γ s ∈ e.source ∧ η s ∈ e.source ∧
      e (γ s) ∈ U ∧ e (η s) ∈ U := by
    have hs0 : ∀ᶠ s in 𝓝 t, s ∈ J := hJ.mem_nhds ht
    have hs1 : ∀ᶠ s in 𝓝 t, γ s ∈ e.source := hx (e.open_source.mem_nhds hxs)
    have hs2 : ∀ᶠ s in 𝓝 t, η s ∈ e.source := hy' (e.open_source.mem_nhds hys)
    have hs3 : ∀ᶠ s in 𝓝 t, e (γ s) ∈ U := hex hU
    have hs4 : ∀ᶠ s in 𝓝 t, e (η s) ∈ U := hey hU'
    filter_upwards [hs0,hs1,hs2,hs3,hs4] with _ h0 h1 h2 h3 h4
    exact ⟨h0,h1,h2,h3,h4⟩
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hdata
  let d := min (r / 2) (1 / (2 * ((K : ℝ) + 1)))
  have hK0 : 0 ≤ (K : ℝ) := K.2
  have hd : 0 < d := lt_min (by linarith) (by positivity)
  have hdr : d < r := (min_le_left _ _).trans_lt (by linarith)
  have hsmall : (K : ℝ)*d < 1 := by
    calc
      (K : ℝ)*d ≤ (K : ℝ)*(1 / (2*((K : ℝ)+1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hK0
      _ < 1 := by
        rw [mul_one_div,div_lt_iff₀ (by positivity)]
        linarith
  have hdJ : Icc (t-d) (t+d) ⊆ ball t r := by
    intro s hs
    rw [mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hsol (s : ℝ) (hs : s ∈ Icc (t-d) (t+d)) :=
    hball (hdJ hs)
  have hl : EqOn (e ∘ γ) (e ∘ η) (Icc (t-d) (t+d)) :=
    bookModelODE_unique_on_short_interval (bookReadout V a) (e ∘ γ) (e ∘ η) U K hK t d hd hsmall
      (fun s hs => (hsol s hs).2.2.2.1) (fun s hs => (hsol s hs).2.2.2.2)
      (fun s hs => bookIntegral_readout_derivative V γ J hγ a s (hsol s hs).1 (hsol s hs).2.1)
      (fun s hs => bookIntegral_readout_derivative V η J hη a s (hsol s hs).1 (hsol s hs).2.2.1)
      (congrArg (e : M → E) heq)
  filter_upwards [Icc_mem_nhds (show t-d < t by linarith) (show t < t+d by linarith)] with s hs
  exact e.injOn (hsol s hs).2.1 (hsol s hs).2.2.1 (hl hs)

/-- The native trajectories agree at every time in the actual open
connected common domain containing their matching initial point. -/
theorem bookIntegral_eqOn_common_domain [T2Space M]
    (V : (x : M) → TangentSpace IE x)
    (hV : ∀ a, ContDiffOn ℝ 1 (bookReadout V a) (chartAt E a).target)
    (γ η : ℝ → M) (J : Set ℝ) (hJ : IsOpen J) (hcJ : IsPreconnected J)
    (hγ : BookIntegralOn V γ J) (hη : BookIntegralOn V η J)
    (t : ℝ) (ht : t ∈ J) (heq : γ t = η t) :
    EqOn γ η J := by
  classical
  let A := {s | s ∈ J ∧ γ s = η s}
  let B := {s | s ∈ J ∧ γ s ≠ η s}
  have hA : IsOpen A := isOpen_iff_mem_nhds.2 (by
    intro s hs
    have H : ∀ᶠ y in 𝓝 s, y ∈ J := hJ.mem_nhds hs.1
    exact H.and (bookIntegral_eventuallyEq V hV γ η J hJ hγ hη s hs.1 hs.2))
  have hh : IsOpen {p : M × M | p.1 ≠ p.2} :=
    (isClosed_eq continuous_fst continuous_snd).isOpen_compl
  have hB : IsOpen B := isOpen_iff_mem_nhds.2 (by
    intro s hs
    have hc := (hγ s hs.1).continuousAt.prodMk (hη s hs.1).continuousAt
    have H : ∀ᶠ y in 𝓝 s, y ∈ J := hJ.mem_nhds hs.1
    have H' : ∀ᶠ y in 𝓝 s, γ y ≠ η y := hc (hh.mem_nhds hs.2)
    exact H.and H')
  have hab : Disjoint A B := Set.disjoint_left.mpr (fun _ ha hb => hb.2 ha.2)
  have hu : J ⊆ A ∪ B := fun s hs =>
    if h : γ s = η s then Or.inl ⟨hs,h⟩ else Or.inr ⟨hs,h⟩
  have ha : (J ∩ A).Nonempty := ⟨t,ht,ht,heq⟩
  exact fun _ hs => (hcJ.subset_left_of_subset_union hA hB hab hu ha hs).2

/-- The literal original local-clock commutation, without supplying
ODE uniqueness or smallness in the original phase space. It applies
to any actual local trajectories at x and g x on their common open
connected time set containing zero. -/
theorem bookNativeLiouville_clock_commutes [T2Space M] [FiniteDimensional ℝ E]
    (S : BookExactSymplecticData (E := E) (M := M)) (g : DG)
    (hgω : BookPreservesTwo S.omega g) (hgα : BookPreservesOne S.alpha g)
    (γ η : ℝ → M) (J : Set ℝ) (hJ : IsOpen J) (hcJ : IsPreconnected J)
    (h0 : (0 : ℝ) ∈ J) (hp : g (γ 0) = η 0)
    (hγ : BookIntegralOn (bookNativeLiouville S.omega S.alpha) γ J)
    (hη : BookIntegralOn (bookNativeLiouville S.omega S.alpha) η J) :
    EqOn ((g : M → M) ∘ γ) η J := by
  let V := bookNativeLiouville S.omega S.alpha
  have hV (a : M) : ContDiffOn ℝ 1 (bookReadout V a) (chartAt E a).target :=
    (bookReadout_liouville_contDiffOn S a).of_le (by simp)
  have hP : ∀ x, mfderiv IE IE g x (V x) = V (g x) :=
    bookNativeLiouville_preserved S.omega S.alpha S.nondegenerate g hgω hgα
  exact bookIntegral_eqOn_common_domain V hV _ η J hJ hcJ
    (bookIntegral_pushforward V g hP γ J hγ) hη 0 h0 hp

/-- The literal two compositions of a given actual local-flow family
agree wherever both trajectories are defined in their common interval
through zero. The family must solve the true ODE, not separately
satisfy a commuting-map conclusion. -/
theorem bookNativeLiouville_local_family_commutes [T2Space M] [FiniteDimensional ℝ E]
    (S : BookExactSymplecticData (E := E) (M := M)) (g : DG)
    (hgω : BookPreservesTwo S.omega g) (hgα : BookPreservesOne S.alpha g)
    (Phi : ℝ → M → M) (J : M → Set ℝ) (hJ : ∀ x, IsOpen (J x))
    (hC : ∀ x, Convex ℝ (J x)) (h0 : ∀ x, (0 : ℝ) ∈ J x)
    (hstart : ∀ x, Phi 0 x = x)
    (hode : ∀ x, BookIntegralOn (bookNativeLiouville S.omega S.alpha) (fun t => Phi t x) (J x))
    (x : M) {t : ℝ} (ht : t ∈ J x ∩ J (g x)) :
    g (Phi t x) = Phi t (g x) := by
  have he := bookNativeLiouville_clock_commutes S g hgω hgα (fun t => Phi t x)
    (fun t => Phi t (g x)) (J x ∩ J (g x)) ((hJ x).inter (hJ (g x)))
    (((hC x).inter (hC (g x))).isPreconnected)
    ⟨h0 x,h0 (g x)⟩ (by simp only [hstart])
    (fun s hs => hode x s hs.1) (fun s hs => hode (g x) s hs.2)
  exact he ht

#print axioms bookNativeLiouville_local_family_commutes
#print axioms bookIntegral_pushforward
#print axioms bookIntegral_readout_derivative
#print axioms bookIntegral_eventuallyEq
#print axioms bookIntegral_eqOn_common_domain
#print axioms bookNativeLiouville_clock_commutes
end CannasHarness.Smooth.HW03ActualExactLiouville
