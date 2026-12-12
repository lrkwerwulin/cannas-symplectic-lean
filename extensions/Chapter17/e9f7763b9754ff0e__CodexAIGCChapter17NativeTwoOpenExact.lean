import CannasHarness.CodexAIGCChapter17NativeSphereTwoExact

/-! A genuine native differential-form Mayer–Vietoris gluing step,
extracted from the proved antipodal 3-sphere argument. A specified
smooth cutoff must vanish on neighborhoods of the missing portions;
a pointwise vanishing hypothesis would not justify zero extension. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric Module IsManifold Filter TopologicalSpace
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch17NativeTwoOpen
open Ch06Homotopy Ch30CartanPrincipal Ch30NativeMoser Ch17Sphere

variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ,F) ∞ M]
local notation "IM" => 𝓘(ℝ,F)
local notation "R" => 𝓘(ℝ,ℝ)

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ M] in
private theorem formAddSmooth {k : ℕ} {A B : Form F M k}
    (hA : A.IsSmooth) (hB : B.IsSmooth) : (A+B).IsSmooth := by
  intro p
  rw [nativeInChart_add]
  exact (hA p).add (hB p)

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ M] in
private theorem formOppSmooth {k : ℕ} {A : Form F M k}
    (hA : A.IsSmooth) : (-A).IsSmooth := by
  rw [← neg_one_smul ℝ A]
  intro p
  rw [nativeInChart_smul]
  exact contDiffOn_const.smul (hA p)

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ M] in
private theorem formSubSmooth {k : ℕ} {A B : Form F M k}
    (hA : A.IsSmooth) (hB : B.IsSmooth) : (A-B).IsSmooth := by
  rw [sub_eq_add_neg]
  exact formAddSmooth hA (formOppSmooth hB)

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ M] in
private theorem extDeriv_sub {k : ℕ} (A B : Form F M k)
    (hA : A.IsSmooth) (hB : B.IsSmooth) :
    (A-B).exteriorDerivative = A.exteriorDerivative - B.exteriorDerivative := by
  rw [sub_eq_add_neg, nativeExteriorDerivative_add _ _ hA (formOppSmooth hB),
    ← neg_one_smul ℝ B,nativeExteriorDerivative_smul,neg_one_smul ℝ B.exteriorDerivative,sub_eq_add_neg]

private theorem scalar_d_add {f g : M → ℝ} (hf : ContMDiff IM R ∞ f) (hg : ContMDiff IM R ∞ g) :
    scalarDifferentialForm (E := F) (f+g) =
      scalarDifferentialForm (E := F) f + scalarDifferentialForm (E := F) g := by
  have h : functionZeroForm (E := F) (f+g) = functionZeroForm f + functionZeroForm g := by
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  rw [← exteriorDerivative_functionZeroForm _ (hf.add hg),
    ← exteriorDerivative_functionZeroForm f hf, ← exteriorDerivative_functionZeroForm g hg,
    h,nativeExteriorDerivative_add _ _ ((functionZeroForm_isSmooth_iff f).mpr hf)
      ((functionZeroForm_isSmooth_iff g).mpr hg)]

private theorem scalar_d_smooth {f : M → ℝ} (hf : ContMDiff IM R ∞ f) :
    (scalarDifferentialForm (E := F) f).IsSmooth := by
  rw [← exteriorDerivative_functionZeroForm f hf]
  exact nativeExteriorDerivative_isSmooth _ ((functionZeroForm_isSmooth_iff f).mpr hf)

private theorem scalar_dd_zero {f : M → ℝ} (hf : ContMDiff IM R ∞ f) :
    (scalarDifferentialForm (E := F) f).exteriorDerivative = 0 := by
  rw [← exteriorDerivative_functionZeroForm f hf]
  exact nativeExteriorDerivative_squared _ ((functionZeroForm_isSmooth_iff f).mpr hf)

private theorem native_form_smooth_of_open_local {k : ℕ} (B : Form F M k)
    (h : ∀ q : M, ∃ U : Opens M, ∃ W : Form F U k,
      q ∈ U ∧ W.IsSmooth ∧ restrictOpenForm U B = W) :
    B.IsSmooth := by
  intro p y hy
  let e := chartAt F p
  obtain ⟨U,W,hU,hW,he⟩ := h (e.symm y)
  have hp : e.symm ⁻¹' (U : Set M) ∈ 𝓝 y :=
    (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hy)).preimage_mem_nhds
      (U.isOpen.mem_nhds hU)
  have ht : e.target ∈ 𝓝 y := e.open_target.mem_nhds hy
  have hS : ContDiffAt ℝ ∞ (Form.inChart (extendOpenForm U W) p) y :=
    (extendOpenForm_smoothOn U W hW p y ⟨hy,hU⟩).contDiffAt (inter_mem ht hp)
  have hEq : Form.inChart B p =ᶠ[𝓝 y] Form.inChart (extendOpenForm U W) p := by
    filter_upwards [hp] with z hz
    let w : U := ⟨e.symm z,hz⟩
    have hV : B (e.symm z) = extendOpenForm U W (e.symm z) :=
      (congrFun he w).trans (extendOpenForm_apply U W w).symm
    change (B (e.symm z)).compContinuousLinearMap _ =
      (extendOpenForm U W (e.symm z)).compContinuousLinearMap _
    rw [hV]
  exact (hS.congr_of_eventuallyEq hEq).contDiffWithinAt


def openIntersection (U W : Opens M) : Opens M :=
  ⟨(U : Set M) ∩ (W : Set M),U.isOpen.inter W.isOpen⟩

/-- Gluing actual smooth primitives through a real open cover, using
degree-one exactness only on the overlap and actual closed-form input. -/
theorem native_closed_two_of_two_opens (U W : Opens M) (hcovers : ∀ p : M, p ∈ U ∨ p ∈ W)
    (hU : ∀ (A : Form F U 2), A.IsSmooth → A.IsClosed →
      ∃ B : Form F U 1, B.IsSmooth ∧ B.exteriorDerivative = A)
    (hW : ∀ (A : Form F W 2), A.IsSmooth → A.IsClosed →
      ∃ B : Form F W 1, B.IsSmooth ∧ B.exteriorDerivative = A)
    (hO : ∀ (A : Form F (openIntersection U W) 1), A.IsSmooth → A.IsClosed →
      ∃ f : openIntersection U W → ℝ, ContMDiff IM R ∞ f ∧ scalarDifferentialForm (E := F) f = A)
    (c : M → ℝ) (hc₀ : ContMDiff IM R ∞ c)
    (hcU : ∀ p : U, (p : M) ∉ openIntersection U W → ∀ᶠ x : U in 𝓝 p, c x = 0)
    (hcW : ∀ p : W, (p : M) ∉ openIntersection U W → ∀ᶠ x : W in 𝓝 p, 1 - c x = 0)
    (A : Form F M 2) (hA : A.IsSmooth) (hc : A.IsClosed) :
    ∃ B : Form F M 1, B.IsSmooth ∧ B.exteriorDerivative = A := by
  classical
  let O := openIntersection U W
  let su : (O : Set M) ⊆ U := inter_subset_left
  let sw : (O : Set M) ⊆ W := inter_subset_right
  let iu := nestedOpenInclusion O U su
  let iw := nestedOpenInclusion O W sw
  have hiu := nestedOpenInclusion_smooth (F := F) O U su
  have hiw := nestedOpenInclusion_smooth (F := F) O W sw
  have dA := nativeForm_exteriorDerivative_zero_of_closed A hc
  have hAon (T : Opens M) : A.IsSmoothOn T := fun p ↦ (hA p).mono inter_subset_left
  have dR (T : Opens M) : (restrictOpenForm T A).IsClosed := by
    apply nativeForm_closed_of_exteriorDerivative_zero _ (restrictOpenForm_smooth T A (hAon T))
    rw [restrictOpenForm_derivative,dA]
    rfl
  obtain ⟨P,hP,hPd⟩ := hU (restrictOpenForm U A)
    (restrictOpenForm_smooth U A (hAon U)) (dR U)
  obtain ⟨Q,hQ,hQd⟩ := hW (restrictOpenForm W A)
    (restrictOpenForm_smooth W A (hAon W)) (dR W)
  let P₀ : Form F O 1 := Form.pullback (E := F) iu P
  let Q₀ : Form F O 1 := Form.pullback (E := F) iw Q
  have hsP : P₀.IsSmooth := nativePullback_isSmooth P hP hiu
  have hsQ : Q₀.IsSmooth := nativePullback_isSmooth Q hQ hiw
  have hDiff : (P₀-Q₀).exteriorDerivative = 0 := by
    rw [extDeriv_sub _ _ hsP hsQ,
      show P₀.exteriorDerivative = Form.pullback iu P.exteriorDerivative from
        nativeExteriorDerivative_pullback _ hP hiu,
      show Q₀.exteriorDerivative = Form.pullback iw Q.exteriorDerivative from
        nativeExteriorDerivative_pullback _ hQ hiw,hPd,hQd]
    funext p
    change Form.pullback (E := F) iu (restrictOpenForm U A) p -
      Form.pullback (E := F) iw (restrictOpenForm W A) p = 0
    dsimp only [iu,iw]
    rw [nestedOpenInclusion_pullback,nestedOpenInclusion_pullback]
    exact sub_self (A p.1)
  obtain ⟨f,hf,hfd⟩ := hO (P₀-Q₀) (formSubSmooth hsP hsQ)
    (nativeForm_closed_of_exteriorDerivative_zero _ (formSubSmooth hsP hsQ) hDiff)
  let g := cutoffScalarExtend U O c f
  let hh₀ : M → ℝ := fun x ↦ 1-c x
  let h := cutoffScalarExtend W O hh₀ f
  have hg := cutoffScalarExtend_smooth U O c f hc₀ hf hcU
  have hh := cutoffScalarExtend_smooth W O hh₀ f (contMDiff_const.sub hc₀) hf hcW
  have hgh : ∀ p : O, g (iu p) + h (iw p) = f p := by
    intro p
    change (if hp : (p : M) ∈ O then c p * f ⟨p,hp⟩ else 0) +
      (if hp : (p : M) ∈ O then (1-c p) * f ⟨p,hp⟩ else 0) = f p
    rw [dif_pos p.2,dif_pos p.2]
    ring
  let Pu := P - scalarDifferentialForm (E := F) g
  let Qw := Q + scalarDifferentialForm (E := F) h
  have hPu : Pu.IsSmooth := formSubSmooth hP (scalar_d_smooth hg)
  have hQw : Qw.IsSmooth := formAddSmooth hQ (scalar_d_smooth hh)
  have hPud : Pu.exteriorDerivative = restrictOpenForm U A := by
    change (P - scalarDifferentialForm (E := F) g).exteriorDerivative = _
    rw [extDeriv_sub _ _ hP (scalar_d_smooth hg),scalar_dd_zero hg,sub_zero,hPd]
  have hQwd : Qw.exteriorDerivative = restrictOpenForm W A := by
    change (Q + scalarDifferentialForm (E := F) h).exteriorDerivative = _
    rw [nativeExteriorDerivative_add _ _ hQ (scalar_d_smooth hh),scalar_dd_zero hh,add_zero,hQd]
  have hfN : (g ∘ iu) + (h ∘ iw) = f := funext hgh
  have hdN : Form.pullback (E := F) iu (scalarDifferentialForm (E := F) g) +
      Form.pullback (E := F) iw (scalarDifferentialForm (E := F) h) = P₀-Q₀ := by
    rw [scalar_d_pullback hiu hg,scalar_d_pullback hiw hh,
      ← scalar_d_add (hg.comp hiu) (hh.comp hiw),hfN,hfd]
  have hAgree (p : O) : Pu (iu p) = Qw (iw p) := by
    have e := congrFun hdN p
    change Form.pullback (E := F) iu (scalarDifferentialForm (E := F) g) p +
      Form.pullback (E := F) iw (scalarDifferentialForm (E := F) h) p =
      Form.pullback (E := F) iu P p - Form.pullback (E := F) iw Q p at e
    dsimp only [iu,iw] at e
    rw [nestedOpenInclusion_pullback,nestedOpenInclusion_pullback,
      nestedOpenInclusion_pullback,nestedOpenInclusion_pullback] at e
    let Dg : F [⋀^Fin 1]→L[ℝ] ℝ := scalarDifferentialForm (E := F) g (iu p)
    let Dh : F [⋀^Fin 1]→L[ℝ] ℝ := scalarDifferentialForm (E := F) h (iw p)
    let Pp : F [⋀^Fin 1]→L[ℝ] ℝ := P (iu p)
    let Qp : F [⋀^Fin 1]→L[ℝ] ℝ := Q (iw p)
    change Dg + Dh = Pp - Qp at e
    change Pp - Dg = Qp + Dh
    apply (sub_eq_iff_eq_add).2
    rw [(sub_eq_iff_eq_add).1 e.symm]
    abel
  let B : Form F M 1 := fun p ↦ if hUP : p ∈ U then Pu ⟨p,hUP⟩ else extendOpenForm W Qw p
  have hBu : restrictOpenForm U B = Pu := by
    funext p
    change (if hUP : p.1 ∈ U then Pu ⟨p.1,hUP⟩ else extendOpenForm W Qw p.1) = Pu p
    rw [dif_pos p.2]
  have hBw : restrictOpenForm W B = Qw := by
    funext p
    change (if hUP : p.1 ∈ U then Pu ⟨p.1,hUP⟩ else extendOpenForm W Qw p.1) = Qw p
    by_cases hUP : p.1 ∈ U
    · rw [dif_pos hUP]
      have hO : p.1 ∈ O := ⟨hUP,p.2⟩
      exact hAgree ⟨p.1,hO⟩
    · rw [dif_neg hUP]
      exact extendOpenForm_apply W Qw p
  have hB := native_form_smooth_of_open_local B (fun p ↦ (hcovers p).elim
    (fun hp ↦ ⟨U,Pu,hp,hPu,hBu⟩) (fun hp ↦ ⟨W,Qw,hp,hQw,hBw⟩))
  refine ⟨B,hB,?_⟩
  have hUbd : restrictOpenForm U B.exteriorDerivative = restrictOpenForm U A := by
    rw [← restrictOpenForm_derivative,hBu,hPud]
  have hWbd : restrictOpenForm W B.exteriorDerivative = restrictOpenForm W A := by
    rw [← restrictOpenForm_derivative,hBw,hQwd]
  funext p
  exact (hcovers p).elim (fun hp ↦ congrFun hUbd ⟨p,hp⟩)
    (fun hp ↦ congrFun hWbd ⟨p,hp⟩)

end CannasHarness.Smooth.Ch17NativeTwoOpen
