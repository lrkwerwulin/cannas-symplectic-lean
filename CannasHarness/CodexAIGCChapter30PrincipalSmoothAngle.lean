import CannasHarness.CodexAIGCChapter30PrincipalWindowMeasure
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Cannas da Silva §30.3, physical 203 / printed 195, b015–017.
Genuine period-one smooth angular charts, including near the cut. -/
noncomputable section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace CannasHarness.Smooth.Ch30LocalDHDensity

section Angle
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G]
    [LieGroup 𝓘(ℝ,ℝ) ∞ G]
local notation "IR" => 𝓘(ℝ,ℝ)

def periodAngle (p : PeriodOneCircleCoordinates G) (t : ℝ) : G :=
  p.exponential (Multiplicative.ofAdd t)

theorem periodAngle_add (p : PeriodOneCircleCoordinates G) (a b : ℝ) :
    periodAngle p (a+b) = periodAngle p a * periodAngle p b :=
  p.exponential.map_mul _ _

@[simp] theorem periodAngle_zero (p : PeriodOneCircleCoordinates G) : periodAngle p 0 = 1 :=
  p.exponential.map_one

theorem periodAngle_derivative_bijective (p : PeriodOneCircleCoordinates G) (a : ℝ) :
    Function.Bijective (mfderiv IR IR (periodAngle p) a : ℝ →L[ℝ] ℝ) := by
  let r : G → G := fun g => g * periodAngle p a
  let q : ℝ → ℝ := fun t => t+a
  have hR : ContMDiff IR IR ∞ r := contMDiff_id.mul contMDiff_const
  have hQ : ContDiff ℝ ∞ q := contDiff_id.add contDiff_const
  have heq : periodAngle p ∘ q = r ∘ periodAngle p := by
    funext t
    exact periodAngle_add p t a
  have h₁ := mfderiv_comp (0:ℝ)
    (p.smooth.mdifferentiableAt (by simp) (x := q 0))
    (hQ.contDiffAt.contMDiffAt.mdifferentiableAt (by simp) (x := (0:ℝ)))
  have h₂ := mfderiv_comp (0:ℝ)
    (hR.mdifferentiableAt (by simp) (x := periodAngle p 0))
    (p.smooth.mdifferentiableAt (by simp) (x := (0:ℝ)))
  change mfderiv IR IR (periodAngle p ∘ q) 0 = _ at h₁
  have hq0 : q 0 = a := zero_add _
  have hq1 : (mfderiv IR IR q 0 : ℝ →L[ℝ] ℝ) (1:ℝ) = (1:ℝ) := by
    rw [mfderiv_eq_fderiv]
    simp [q,fderiv_add_const]
    rfl
  rw [heq,h₂] at h₁
  have H := DFunLike.congr_fun h₁ (1:ℝ)
  change (mfderiv IR IR r (periodAngle p 0)) ((mfderiv IR IR (periodAngle p) 0 : ℝ →L[ℝ] ℝ) (1:ℝ)) =
    (mfderiv IR IR (periodAngle p) (q 0)) ((mfderiv IR IR q 0 : ℝ →L[ℝ] ℝ) (1:ℝ)) at H
  have hD0 : (mfderiv IR IR (periodAngle p) 0 : ℝ →L[ℝ] ℝ) (1:ℝ) = (1:ℝ) :=
    p.derivative_one
  rw [hD0,hq1,hq0,periodAngle_zero] at H
  let s : G → G := fun g => g * (periodAngle p a)⁻¹
  have hS : ContMDiff IR IR ∞ s := contMDiff_id.mul contMDiff_const
  have hs : s ∘ r = id := by funext g; simp [s,r,mul_assoc]
  have hL := mfderiv_comp (1:G) (hS.mdifferentiableAt (by simp) (x := r 1))
    (hR.mdifferentiableAt (by simp) (x := (1:G)))
  rw [hs,mfderiv_id] at hL
  have hNr : (mfderiv IR IR r (1:G) : ℝ →L[ℝ] ℝ) (1:ℝ) ≠ 0 := by
    intro h
    have K := DFunLike.congr_fun hL (1:ℝ)
    change (1:ℝ) = (mfderiv IR IR s (r 1)) ((mfderiv IR IR r (1:G) : ℝ →L[ℝ] ℝ) (1:ℝ)) at K
    rw [h,map_zero] at K
    exact (one_ne_zero : (1:ℝ) ≠ 0) K
  let L : ℝ →L[ℝ] ℝ := mfderiv IR IR (periodAngle p) a
  have hL1 : (L : ℝ →L[ℝ] ℝ) (1:ℝ) ≠ 0 := H ▸ hNr
  have hl (t : ℝ) : L t = t * L 1 := by
    calc
      L t = L (t • (1:ℝ)) := by simp
      _ = t * L 1 := map_smul L t 1
  change Function.Bijective (L : ℝ → ℝ)
  constructor
  · intro x y h
    rw [hl x,hl y] at h
    exact mul_right_cancel₀ hL1 h
  · intro y
    exact ⟨y/L 1,by rw [hl,div_mul_cancel₀ _ hL1]⟩

/-- A genuine smooth local inverse of the period-one parameter around
every angle, also at the representative of the cut. -/
theorem periodAngle_localDiffeomorph (p : PeriodOneCircleCoordinates G) (a : ℝ) :
    IsLocalDiffeomorphAt IR IR ∞ (periodAngle p) a := by
  classical
  let H := chartAt ℝ (periodAngle p a)
  let F : ℝ → ℝ := H ∘ periodAngle p
  have hext : (extChartAt IR (periodAngle p a) : G → ℝ) = H := by
    simp [H,extChartAt]
  have hc : ContMDiffAt IR IR ∞ (periodAngle p) a := p.smooth a
  have hF : ContDiffAt ℝ ∞ F a := by
    have h := (contMDiffAt_iff_target.mp hc).2
    rw [hext] at h
    exact h.contDiffAt
  have hDm : (mfderiv IR IR (periodAngle p) a : ℝ →L[ℝ] ℝ) = fderiv ℝ F a := by
    have hp := hc.mdifferentiableAt (by simp)
    simp [mfderiv,hp,writtenInExtChartAt,F,H,extChartAt]
  have hb : Function.Bijective (fderiv ℝ F a) := hDm ▸ periodAngle_derivative_bijective p a
  let L := ((LinearEquiv.ofBijective (fderiv ℝ F a).toLinearMap hb).toContinuousLinearEquiv)
  have hL : HasFDerivAt F (L : ℝ →L[ℝ] ℝ) a :=
    (hF.differentiableAt (by simp)).hasFDerivAt
  have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
  let e := hF.toOpenPartialHomeomorph F hL hne
  have hea : a ∈ e.source := hF.mem_toOpenPartialHomeomorph_source hL hne
  have heF : (e : ℝ → ℝ) = F := rfl
  have hPa : periodAngle p a ∈ H.source := mem_chart_source _ _
  have hFa : F a ∈ H.target := H.map_source hPa
  let U : Set ℝ := periodAngle p ⁻¹' H.source
  have hU : IsOpen U := H.open_source.preimage p.smooth.continuous
  let e' := e.restrOpen U hU
  let k := e'.trans H.symm
  have hea' : a ∈ e'.source := ⟨hea,hPa⟩
  have hka : a ∈ k.source := ⟨hea',hFa⟩
  have hforward : EqOn k (periodAngle p) k.source := by
    intro t ht
    have hu : t ∈ e.source ∧ periodAngle p t ∈ H.source := ht.1
    exact H.left_inv hu.2
  have htosmooth : ContMDiffOn IR IR ∞ k k.source :=
    p.smooth.contMDiffOn.congr hforward
  have hcH : ContMDiffOn IR IR ∞ H H.source := contMDiffOn_chart
  have hinsmooth : ContMDiffOn IR IR ∞ k.symm k.target := by
    intro g hg
    have hg' : H g ∈ e'.target := (show g ∈ H.source ∧ H g ∈ e'.target from hg).2
    have hgH : g ∈ H.source := (show g ∈ H.source ∧ H g ∈ e'.target from hg).1
    have hx : e.symm (H g) ∈ e.source ∧ periodAngle p (e.symm (H g)) ∈ H.source :=
      e'.map_target hg'
    let t := e.symm (H g)
    have hHt := hcH.contMDiffAt (H.open_source.mem_nhds hx.2)
    have ht := p.smooth.contMDiffAt (x := t)
    have hf : ContDiffAt ℝ ∞ F t :=
      (hHt.comp t ht).contDiffAt
    have hDER := mfderiv_comp t (hHt.mdifferentiableAt (by simp)) (ht.mdifferentiableAt (by simp))
    have hHE : H.MDifferentiable IR IR :=
      mdifferentiable_chart (periodAngle p a)
    have hbijH := (hHE.mfderiv hx.2).bijective
    have hbij : Function.Bijective (fderiv ℝ F t) := by
      rw [← mfderiv_eq_fderiv]
      change Function.Bijective (mfderiv IR IR (H ∘ periodAngle p) t)
      rw [hDER]
      exact hbijH.comp (periodAngle_derivative_bijective p t)
    let Lt := ((LinearEquiv.ofBijective (fderiv ℝ F t).toLinearMap hbij).toContinuousLinearEquiv)
    have hLt : HasFDerivAt e (Lt : ℝ →L[ℝ] ℝ) t := by
      rw [heF]
      exact (hf.differentiableAt (by simp)).hasFDerivAt
    have hgEt : H g ∈ e.target := e.map_source hx.1 |> fun h => by
      have hr : e (e.symm (H g)) = H g := e'.right_inv hg'
      rwa [hr] at h
    have hi := e.contDiffAt_symm hgEt hLt (heF ▸ hf)
    exact ((hi.contMDiffAt.comp g (hcH.contMDiffAt (H.open_source.mem_nhds hgH)))).contMDiffWithinAt
  exact ⟨{ __ := k.toPartialEquiv
           open_source := k.open_source
           open_target := k.open_target
           contMDiffOn_toFun := htosmooth
           contMDiffOn_invFun := hinsmooth }, hka,hforward.symm⟩

/-- The actual period coordinate, restricted to any open injective range,
is a smooth partial chart. This combines the local inverse charts without
declaring a smooth inverse on the full circle. -/
theorem periodAngle_openChart (p : PeriodOneCircleCoordinates G)
    (S : Set ℝ) (hS : IsOpen S) (hinj : InjOn (periodAngle p) S) :
    ∃ e : OpenPartialHomeomorph ℝ G, e.source = S ∧
      e.target = periodAngle p '' S ∧ (e : ℝ → G) = periodAngle p ∧
      ContMDiffOn IR IR ∞ e e.source ∧ ContMDiffOn IR IR ∞ e.symm e.target := by
  classical
  have hloc : IsLocalDiffeomorph IR IR ∞ (periodAngle p) := periodAngle_localDiffeomorph p
  let u := hinj.toPartialEquiv (periodAngle p) S
  let e := OpenPartialHomeomorph.ofContinuousOpen u p.smooth.continuous.continuousOn hloc.isOpenMap hS
  refine ⟨e,rfl,rfl,rfl,p.smooth.contMDiffOn,?_⟩
  intro g hg
  let a := e.symm g
  have ha : a ∈ S := e.map_target hg
  obtain ⟨k,hka,hk⟩ := hloc a
  have hkg : k a = g := (hk hka).symm.trans (e.right_inv hg)
  have hkt : g ∈ k.target := hkg ▸ k.toOpenPartialHomeomorph.map_source hka
  have hks : k.symm g = a := by
    rw [← hkg]
    exact k.toOpenPartialHomeomorph.left_inv hka
  have hs : ContMDiffAt IR IR ∞ k.symm g :=
    k.contMDiffOn_invFun.contMDiffAt (k.open_target.mem_nhds hkt)
  have hn : ∀ᶠ g' in 𝓝 g, g' ∈ k.target ∧ k.symm g' ∈ S := by
    have h₁ : ∀ᶠ g' in 𝓝 g, g' ∈ k.target := k.open_target.mem_nhds hkt
    have h₂ : ∀ᶠ g' in 𝓝 g, k.symm g' ∈ S :=
      (hs.continuousAt.tendsto) (hS.mem_nhds (hks.symm ▸ ha))
    exact h₁.and h₂
  have heq : (e.symm : G → ℝ) =ᶠ[𝓝 g] k.symm := by
    filter_upwards [hn] with g' hg'
    have h1 : k.symm g' ∈ k.source := k.toOpenPartialHomeomorph.map_target hg'.1
    have h2 : periodAngle p (k.symm g') = g' :=
      (hk h1).trans (k.toOpenPartialHomeomorph.right_inv hg'.1)
    change e.symm g' = k.symm g'
    exact (congrArg e.symm h2.symm).trans (e.left_inv hg'.2)
  exact (hs.congr_of_eventuallyEq heq).contMDiffWithinAt

/-- One actual smooth full open turn, with complement precisely the cut. -/
theorem periodAngle_puncturedChart (p : PeriodOneCircleCoordinates G) :
    ∃ e : OpenPartialHomeomorph ℝ G, e.source = Ioo (0:ℝ) 1 ∧
      e.target = ({1} : Set G)ᶜ ∧ (e : ℝ → G) = periodAngle p ∧
      ContMDiffOn IR IR ∞ e e.source ∧ ContMDiffOn IR IR ∞ e.symm e.target := by
  have h := periodOne_bijOn_punctured p
  obtain ⟨e,he,ht,hf,hs,hi⟩ := periodAngle_openChart p _ isOpen_Ioo h.injOn
  exact ⟨e,he,ht.trans h.image_eq,hf,hs,hi⟩

/-- The complementary angular chart through the point omitted by the full
turn is itself a literal exponential chart on a half-width interval. -/
theorem periodAngle_cutChart (p : PeriodOneCircleCoordinates G) :
    ∃ e : OpenPartialHomeomorph ℝ G, e.source = Ioo (-1/2:ℝ) (1/2) ∧
      (1:G) ∈ e.target ∧ (e : ℝ → G) = periodAngle p ∧
      ContMDiffOn IR IR ∞ e e.source ∧ ContMDiffOn IR IR ∞ e.symm e.target := by
  have hInj : InjOn (periodAngle p) (Ioo (-1/2:ℝ) (1/2)) := by
    intro x hx y hy hxy
    have H := periodAngle_add p (x-y) y
    rw [sub_add_cancel,hxy] at H
    have hK : periodAngle p (x-y) = 1 := by
      apply mul_right_cancel (b := periodAngle p y)
      simpa only [one_mul] using H.symm
    obtain ⟨j,hj⟩ := (p.kernel_int _).mp hK
    have h0 : (-1:ℝ) < (j:ℝ) := by rw [hj]; linarith [hx.1,hy.2]
    have h1 : (j:ℝ) < (1:ℝ) := by rw [hj]; linarith [hx.2,hy.1]
    have hl : (-1:ℤ) < j := by exact_mod_cast h0
    have hh : j < (1:ℤ) := by exact_mod_cast h1
    have hJ : j = 0 := by omega
    rw [hJ,Int.cast_zero] at hj
    linarith
  obtain ⟨e,hs,ht,hf,he,hi⟩ := periodAngle_openChart p _ isOpen_Ioo hInj
  refine ⟨e,hs,?_,hf,he,hi⟩
  rw [ht]
  exact ⟨0, by constructor <;> norm_num, periodAngle_zero p⟩

end Angle
section Principal
variable {m : ℕ} {Z B G : Type*}
  [TopologicalSpace Z] [ChartedSpace (LevelModel m) Z]
  [TopologicalSpace B] [ChartedSpace (ReducedModel m) B]
  [IsManifold 𝓘(ℝ, ReducedModel m) ∞ B]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G]
local notation "FB" => ReducedModel m
local notation "E" => LevelModel m
local notation "IB" => 𝓘(ℝ,FB)
local notation "IL" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Assemble the genuine principal trivialization, native base chart,
actual angular chart, and identity time coordinate. The same construction
applies to the full open turn and to the chart through the cut. -/
theorem principalAngleProduct_chart
    (ψ : SmoothAction ℝ G E Z) (π : Z → B) (hp : IsPrincipalBundle (F := FB) ψ π)
    (y : B) (a : OpenPartialHomeomorph ℝ G)
    (ha : ContMDiffOn IR IR ∞ a a.source)
    (ha' : ContMDiffOn IR IR ∞ a.symm a.target) :
    ∃ U : Set B, IsOpen U ∧ y ∈ U ∧
    ∃ e : OpenPartialHomeomorph Z (B × G), e.source = π ⁻¹' U ∧
      e.target = U ×ˢ (univ : Set G) ∧
    ∃ k : OpenPartialHomeomorph ((FB × ℝ) × ℝ) (Z × ℝ),
      k.source = (((chartAt FB y).target ∩ (chartAt FB y).symm ⁻¹' U) ×ˢ a.source) ×ˢ
        (univ : Set ℝ) ∧
      (∀ p : (FB × ℝ) × ℝ, k p = (e.symm ((chartAt FB y).symm p.1.1,a p.1.2),p.2)) ∧
      ContMDiffOn (((IB).prod IR).prod IR) ((IL).prod IR) ∞ k k.source ∧
      ContMDiffOn ((IL).prod IR) (((IB).prod IR).prod IR) ∞ k.symm k.target := by
  obtain ⟨U,hU,hy,e,hes,het,he,he',_,_⟩ := hp.locally_trivial y
  let c := ((chartAt FB y).symm).prod a
  let d := c.trans e.symm
  let k := d.prod (OpenPartialHomeomorph.refl ℝ)
  have hc : ContMDiffOn ((IB).prod IR) ((IB).prod IR) ∞ c c.source := by
    exact (contMDiffOn_chart_symm (I := IB) (x := y)).prodMap ha
  have hc' : ContMDiffOn ((IB).prod IR) ((IB).prod IR) ∞ c.symm c.target := by
    exact (contMDiffOn_chart (I := IB) (x := y)).prodMap ha'
  have hd : ContMDiffOn ((IB).prod IR) IL ∞ d d.source :=
    he'.comp (hc.mono inter_subset_left) inter_subset_right
  have hd' : ContMDiffOn IL ((IB).prod IR) ∞ d.symm d.target :=
    hc'.comp (he.mono inter_subset_left) inter_subset_right
  refine ⟨U,hU,hy,e,hes,het,k,?_,fun _ => rfl,?_,?_⟩
  · rw [show k.source = d.source ×ˢ (univ : Set ℝ) from rfl,show d = c.trans e.symm from rfl,OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source,het,show c = (chartAt FB y).symm.prod a from rfl,OpenPartialHomeomorph.prod_source]
    ext z
    change ((z.1.1 ∈ (chartAt FB y).target ∧ z.1.2 ∈ a.source) ∧
      ((chartAt FB y).symm z.1.1 ∈ U ∧ a z.1.2 ∈ (univ : Set G))) ∧ z.2 ∈ (univ : Set ℝ)
      ↔ ((z.1.1 ∈ (chartAt FB y).target ∧ (chartAt FB y).symm z.1.1 ∈ U) ∧
        z.1.2 ∈ a.source) ∧ z.2 ∈ (univ : Set ℝ)
    simp only [mem_univ,and_true]
    tauto
  · exact hd.prodMap contMDiff_id.contMDiffOn
  · exact hd'.prodMap contMDiff_id.contMDiffOn

end Principal

#print axioms periodAngle_add
#print axioms periodAngle_derivative_bijective
#print axioms periodAngle_localDiffeomorph
#print axioms periodAngle_openChart
#print axioms periodAngle_puncturedChart
#print axioms periodAngle_cutChart
#print axioms principalAngleProduct_chart
end CannasHarness.Smooth.Ch30LocalDHDensity
