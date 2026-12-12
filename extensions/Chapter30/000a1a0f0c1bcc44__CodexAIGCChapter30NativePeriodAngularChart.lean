import CannasHarness.CodexAIGCChapter30NativePeriodAngleCore
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Actual smooth period-one and punctured angular charts in the fixed
native installed circle atlas, not a separately supplied chart. The
local inverse and glue are the frozen PrincipalSmoothAngle proof with
only model-relative typing, driven by the actual derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Function
open scoped Topology Manifold ContDiff
open CannasHarness.Smooth
namespace CannasHarness.Smooth.Ch30NativeMoser

local notation "CL" => NativeCircleLieModel
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IL" => 𝓘(ℝ,CL)

/-- The genuine period-one circle parameter makes one injective turn on the
open unit interval, and misses exactly the identity. No assertion about its
smooth inverse is part of this result. -/
theorem nativePeriodAngle_bijOn_punctured :
    Set.BijOn nativePeriodAngle (Ioo (0:ℝ) 1) ({1} : Set Circle)ᶜ := by
  let f := nativePeriodAngle
  change Set.BijOn f _ _
  have hadd (a b : ℝ) : f (a+b) = f a * f b := nativePeriodAngle_add a b
  have hzero : f 0 = 1 := nativePeriodAngle_zero
  have hker (a : ℝ) : f a = 1 ↔ ∃ j : ℤ, (j : ℝ) = a := nativePeriodAngle_kernel a
  have hnone (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : f t ≠ 1 := by
    intro he
    obtain ⟨j,hj⟩ := (hker _).mp he
    have h0 : (0:ℤ) < j := by exact_mod_cast hj ▸ ht.1
    have h1 : j < (1:ℤ) := by exact_mod_cast hj ▸ ht.2
    omega
  refine ⟨fun t ht => hnone t ht, ?_, ?_⟩
  · intro x hx y hy hxy
    have hk : f (x-y) = 1 := by
      have h := hadd (x-y) y
      rw [sub_add_cancel,hxy] at h
      apply mul_right_cancel (b := f y)
      simpa only [one_mul] using h.symm
    obtain ⟨j,hj⟩ := (hker _).mp hk
    have hlo : (-1:ℝ) < (j:ℝ) := by rw [hj]; linarith [hx.1,hy.2]
    have hhi : (j:ℝ) < (1:ℝ) := by rw [hj]; linarith [hx.2,hy.1]
    have h0 : (-1:ℤ) < j := by exact_mod_cast hlo
    have h1 : j < (1:ℤ) := by exact_mod_cast hhi
    have hz : j = 0 := by omega
    rw [hz,Int.cast_zero] at hj
    linarith
  · intro g hg
    obtain ⟨t,ht⟩ := nativePeriodAngle_onto g
    change f t = g at ht
    have hi : f (⌊t⌋ : ℝ) = 1 := (hker _).mpr ⟨_,rfl⟩
    have hf : f (Int.fract t) = g := by
      simpa only [Int.fract_add_floor,hi,mul_one,ht] using (hadd (Int.fract t) (⌊t⌋:ℝ)).symm
    have hz : 0 < Int.fract t := by
      refine lt_of_le_of_ne (Int.fract_nonneg _) ?_
      intro he
      have hn : g ≠ 1 := hg
      exact hn (by simpa only [← he,hzero] using hf.symm)
    exact ⟨Int.fract t,⟨hz,Int.fract_lt_one _⟩,hf⟩


/-- A genuine smooth local inverse of the period-one parameter around
every angle, also at the representative of the cut. -/
theorem nativePeriodAngle_localDiffeomorph (a : ℝ) :
    IsLocalDiffeomorphAt IR IL ∞ (nativePeriodAngle) a := by
  classical
  let H := chartAt CL (nativePeriodAngle a)
  let F : ℝ → CL := H ∘ nativePeriodAngle
  have hext : (extChartAt IL (nativePeriodAngle a) : Circle → CL) = H := by
    simp [H,extChartAt]
  have hc : ContMDiffAt IR IL ∞ (nativePeriodAngle) a := nativePeriodAngle_smooth a
  have hF : ContDiffAt ℝ ∞ F a := by
    have h := (contMDiffAt_iff_target.mp hc).2
    rw [hext] at h
    exact h.contDiffAt
  have hDm : (mfderiv IR IL (nativePeriodAngle) a : ℝ →L[ℝ] CL) = fderiv ℝ F a := by
    have hp := hc.mdifferentiableAt (by simp)
    simp [mfderiv,hp,writtenInExtChartAt,F,H,extChartAt]
  have hb : Function.Bijective (fderiv ℝ F a) := hDm ▸ nativePeriodAngle_derivative_bijective a
  let L := ((LinearEquiv.ofBijective (fderiv ℝ F a).toLinearMap hb).toContinuousLinearEquiv)
  have hL : HasFDerivAt F (L : ℝ →L[ℝ] CL) a :=
    (hF.differentiableAt (by simp)).hasFDerivAt
  have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
  let e := hF.toOpenPartialHomeomorph F hL hne
  have hea : a ∈ e.source := hF.mem_toOpenPartialHomeomorph_source hL hne
  have heF : (e : ℝ → CL) = F := rfl
  have hPa : nativePeriodAngle a ∈ H.source := mem_chart_source _ _
  have hFa : F a ∈ H.target := H.map_source hPa
  let U : Set ℝ := nativePeriodAngle ⁻¹' H.source
  have hU : IsOpen U := H.open_source.preimage nativePeriodAngle_smooth.continuous
  let e' := e.restrOpen U hU
  let k := e'.trans H.symm
  have hea' : a ∈ e'.source := ⟨hea,hPa⟩
  have hka : a ∈ k.source := ⟨hea',hFa⟩
  have hforward : EqOn k (nativePeriodAngle) k.source := by
    intro t ht
    have hu : t ∈ e.source ∧ nativePeriodAngle t ∈ H.source := ht.1
    exact H.left_inv hu.2
  have htosmooth : ContMDiffOn IR IL ∞ k k.source :=
    nativePeriodAngle_smooth.contMDiffOn.congr hforward
  have hcH : ContMDiffOn IL IL ∞ H H.source := contMDiffOn_chart
  have hinsmooth : ContMDiffOn IL IR ∞ k.symm k.target := by
    intro g hg
    have hg' : H g ∈ e'.target := (show g ∈ H.source ∧ H g ∈ e'.target from hg).2
    have hgH : g ∈ H.source := (show g ∈ H.source ∧ H g ∈ e'.target from hg).1
    have hx : e.symm (H g) ∈ e.source ∧ nativePeriodAngle (e.symm (H g)) ∈ H.source :=
      e'.map_target hg'
    let t := e.symm (H g)
    have hHt := hcH.contMDiffAt (H.open_source.mem_nhds hx.2)
    have ht := nativePeriodAngle_smooth.contMDiffAt (x := t)
    have hf : ContDiffAt ℝ ∞ F t :=
      (hHt.comp t ht).contDiffAt
    have hDER := mfderiv_comp t (hHt.mdifferentiableAt (by simp)) (ht.mdifferentiableAt (by simp))
    have hHE : H.MDifferentiable IL IL :=
      mdifferentiable_chart (nativePeriodAngle a)
    have hbijH := (hHE.mfderiv hx.2).bijective
    have hbij : Function.Bijective (fderiv ℝ F t) := by
      rw [← mfderiv_eq_fderiv]
      change Function.Bijective (mfderiv IR IL (H ∘ nativePeriodAngle) t)
      rw [hDER]
      exact hbijH.comp (nativePeriodAngle_derivative_bijective t)
    let Lt := ((LinearEquiv.ofBijective (fderiv ℝ F t).toLinearMap hbij).toContinuousLinearEquiv)
    have hLt : HasFDerivAt e (Lt : ℝ →L[ℝ] CL) t := by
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
theorem nativePeriodAngle_openChart
    (S : Set ℝ) (hS : IsOpen S) (hinj : InjOn (nativePeriodAngle) S) :
    ∃ e : OpenPartialHomeomorph ℝ Circle, e.source = S ∧
      e.target = nativePeriodAngle '' S ∧ (e : ℝ → Circle) = nativePeriodAngle ∧
      ContMDiffOn IR IL ∞ e e.source ∧ ContMDiffOn IL IR ∞ e.symm e.target := by
  classical
  have hloc : IsLocalDiffeomorph IR IL ∞ (nativePeriodAngle) := nativePeriodAngle_localDiffeomorph
  let u := hinj.toPartialEquiv (nativePeriodAngle) S
  let e := OpenPartialHomeomorph.ofContinuousOpen u nativePeriodAngle_smooth.continuous.continuousOn hloc.isOpenMap hS
  refine ⟨e,rfl,rfl,rfl,nativePeriodAngle_smooth.contMDiffOn,?_⟩
  intro g hg
  let a := e.symm g
  have ha : a ∈ S := e.map_target hg
  obtain ⟨k,hka,hk⟩ := hloc a
  have hkg : k a = g := (hk hka).symm.trans (e.right_inv hg)
  have hkt : g ∈ k.target := hkg ▸ k.toOpenPartialHomeomorph.map_source hka
  have hks : k.symm g = a := by
    rw [← hkg]
    exact k.toOpenPartialHomeomorph.left_inv hka
  have hs : ContMDiffAt IL IR ∞ k.symm g :=
    k.contMDiffOn_invFun.contMDiffAt (k.open_target.mem_nhds hkt)
  have hn : ∀ᶠ g' in 𝓝 g, g' ∈ k.target ∧ k.symm g' ∈ S := by
    have h₁ : ∀ᶠ g' in 𝓝 g, g' ∈ k.target := k.open_target.mem_nhds hkt
    have h₂ : ∀ᶠ g' in 𝓝 g, k.symm g' ∈ S :=
      (hs.continuousAt.tendsto) (hS.mem_nhds (hks.symm ▸ ha))
    exact h₁.and h₂
  have heq : (e.symm : Circle → ℝ) =ᶠ[𝓝 g] k.symm := by
    filter_upwards [hn] with g' hg'
    have h1 : k.symm g' ∈ k.source := k.toOpenPartialHomeomorph.map_target hg'.1
    have h2 : nativePeriodAngle (k.symm g') = g' :=
      (hk h1).trans (k.toOpenPartialHomeomorph.right_inv hg'.1)
    change e.symm g' = k.symm g'
    exact (congrArg e.symm h2.symm).trans (e.left_inv hg'.2)
  exact (hs.congr_of_eventuallyEq heq).contMDiffWithinAt

/-- One actual smooth full open turn, with complement precisely the cut. -/
theorem nativePeriodAngle_puncturedChart :
    ∃ e : OpenPartialHomeomorph ℝ Circle, e.source = Ioo (0:ℝ) 1 ∧
      e.target = ({1} : Set Circle)ᶜ ∧ (e : ℝ → Circle) = nativePeriodAngle ∧
      ContMDiffOn IR IL ∞ e e.source ∧ ContMDiffOn IL IR ∞ e.symm e.target := by
  have h := nativePeriodAngle_bijOn_punctured
  obtain ⟨e,he,ht,hf,hs,hi⟩ := nativePeriodAngle_openChart _ isOpen_Ioo h.injOn
  exact ⟨e,he,ht.trans h.image_eq,hf,hs,hi⟩


/-- The complementary angular chart through the point omitted by the full
turn is itself a literal exponential chart on a half-width interval. -/
theorem nativePeriodAngle_cutChart :
    ∃ e : OpenPartialHomeomorph ℝ Circle, e.source = Ioo (-1/2:ℝ) (1/2) ∧
      (1:Circle) ∈ e.target ∧ (e : ℝ → Circle) = nativePeriodAngle ∧
      ContMDiffOn IR IL ∞ e e.source ∧ ContMDiffOn IL IR ∞ e.symm e.target := by
  have hInj : InjOn (nativePeriodAngle) (Ioo (-1/2:ℝ) (1/2)) := by
    intro x hx y hy hxy
    have H := nativePeriodAngle_add (x-y) y
    rw [sub_add_cancel,hxy] at H
    have hK : nativePeriodAngle (x-y) = 1 := by
      apply mul_right_cancel (b := nativePeriodAngle y)
      simpa only [one_mul] using H.symm
    obtain ⟨j,hj⟩ := (nativePeriodAngle_kernel _).mp hK
    have h0 : (-1:ℝ) < (j:ℝ) := by rw [hj]; linarith [hx.1,hy.2]
    have h1 : (j:ℝ) < (1:ℝ) := by rw [hj]; linarith [hx.2,hy.1]
    have hl : (-1:ℤ) < j := by exact_mod_cast h0
    have hh : j < (1:ℤ) := by exact_mod_cast h1
    have hJ : j = 0 := by omega
    rw [hJ,Int.cast_zero] at hj
    linarith
  obtain ⟨e,hs,ht,hf,he,hi⟩ := nativePeriodAngle_openChart _ isOpen_Ioo hInj
  refine ⟨e,hs,?_,hf,he,hi⟩
  rw [ht]
  exact ⟨0, by constructor <;> norm_num, nativePeriodAngle_zero⟩

end CannasHarness.Smooth.Ch30NativeMoser

#print axioms CannasHarness.Smooth.Ch30NativeMoser.nativePeriodAngle_bijOn_punctured
#print axioms CannasHarness.Smooth.Ch30NativeMoser.nativePeriodAngle_localDiffeomorph
#print axioms CannasHarness.Smooth.Ch30NativeMoser.nativePeriodAngle_puncturedChart
#print axioms CannasHarness.Smooth.Ch30NativeMoser.nativePeriodAngle_cutChart
