import CannasHarness.CannasSix.Ch18.RegularIntegralLevelKernel
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! A source distinction in Cannas da Silva, Theorem 18.12(a),
printed p.110 (physical PDF 118:b012). On the genuine Darboux open domain
q₁ q₂ < 1, both Hamiltonian coordinate trajectories through the origin
are complete on its zero-momentum level, but the first trajectory
through the point q=(0,1) in the same connected component is not.
Thus completeness of each separate flow through one point does not yield
the book's actual global linear-flow conclusion. This does not refute
Lemma 18.11, whose hypothesis is completeness on the entire level. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

noncomputable section
open Set Function Filter TopologicalSpace
open scoped ContDiff Manifold BigOperators Topology

namespace CannasHarness.Smooth.Ch18PointwiseComplete
open Ch18RegularIntegralLevel

abbrev V := IntegralCoordinates 2
abbrev P := DarbouxModel 2
local notation "IP" => 𝓘(ℝ,P)
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)

def domain : Opens P :=
  ⟨{x | x.1 (0 : Fin 2) * x.1 (1 : Fin 2) < 1},
    isOpen_lt
      (((EuclideanSpace.proj (0 : Fin 2) : V →L[ℝ] ℝ).continuous.comp continuous_fst).mul
        ((EuclideanSpace.proj (1 : Fin 2) : V →L[ℝ] ℝ).continuous.comp continuous_fst))
      continuous_const⟩

abbrev S := ↥domain

private def qL (i : Fin 2) : P →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ V V)

private def pL (i : Fin 2) : P →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ V V)

private def θ (i : Fin 2) : P →L[ℝ] P [⋀^Fin 1]→L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := P)
      (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp (pL i) (qL i))

private def phaseOmega : P [⋀^Fin 2]→L[ℝ] ℝ :=
  ∑ i : Fin 2, -ContinuousAlternatingMap.alternatizeUncurryFin (θ i)

private theorem phaseOmega_eval (u v : P) : phaseOmega ![u,v] = standardFormValue u v := by
  unfold phaseOmega standardFormValue
  rw [ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rw [Fin.sum_univ_two]
  change -(((-1 : ℤ) ^ (0 : ℕ)) • (u.2 i * v.1 i) +
    ((-1 : ℤ) ^ (1 : ℕ)) • (v.2 i * u.1 i)) = _
  simp only [pow_zero, pow_one, one_zsmul, neg_zsmul]
  ring

private theorem single_eval (i j : Fin 2) (t : ℝ) :
    (EuclideanSpace.single i t : V) j = if j = i then t else 0 := by
  simp [EuclideanSpace.single, PiLp.single_apply, eq_comm]

private theorem qTest (u : P) (i : Fin 2) :
    standardFormValue u (0,EuclideanSpace.single i 1) = u.1 i := by
  classical
  simp [standardFormValue,mul_ite]

private theorem pTest (u : P) (i : Fin 2) :
    standardFormValue u (EuclideanSpace.single i 1,0) = -u.2 i := by
  classical
  fin_cases i <;> simp [standardFormValue]

private theorem incl_contMDiff : ContMDiff IP IP ∞ (Subtype.val : S → P) :=
  contMDiff_subtype_val

-- The open chart has the ambient identity as its coordinate germ.
-- This is the Euclidean specialization of the archived
-- CodexAIGCChapter16LocalDolbeaultVanishing.mfderiv_openInclusion.
private theorem incl_mfderiv (x : S) :
    mfderiv IP IP (Subtype.val : S → P) x = ContinuousLinearMap.id ℝ P := by
  have hd : MDifferentiableAt IP IP (Subtype.val : S → P) x :=
    incl_contMDiff.mdifferentiableAt (by simp)
  rw [mfderiv, if_pos hd, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  change fderiv ℝ (fun y : P => chartAt P x.val ((chartAt P x).symm y).val)
    (chartAt P x x) = _
  have h := domain.chartAt_subtype_val_symm_eventuallyEq (H := P) (x := x)
  have h' : (fun y : P => chartAt P x.val ((chartAt P x).symm y).val) =ᶠ[
      𝓝 (chartAt P x.val x.val)] id := by
    filter_upwards [h, (chartAt P x.val).open_target.mem_nhds
      ((chartAt P x.val).map_source (mem_chart_source P x.val))] with y hy hyt
    change (chartAt P x.val).symm y = ((chartAt P x).symm y).val at hy
    rw [← hy, (chartAt P x.val).right_inv hyt]
    rfl
  change fderiv ℝ _ (chartAt P x.val x.val) = _
  rw [h'.fderiv_eq, fderiv_id]

theorem openSubtypeInclusion_hasMFDerivAt (x : S) :
    HasMFDerivAt IP IP (Subtype.val : S → P) x (ContinuousLinearMap.id ℝ P) :=
  incl_mfderiv x ▸ (incl_contMDiff.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)).hasMFDerivAt

private theorem inverseChart_mfderiv (x : S) (y : P) (hy : y ∈ (chartAt P x).target) :
    mfderiv IP IP (chartAt P x).symm y = ContinuousLinearMap.id ℝ P := by
  let e := chartAt P x
  let A := (Subtype.val : S → P)
  have h : A ∘ e.symm =ᶠ[𝓝 y] (id : P → P) := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    have H := (chartAt P x.val).subtypeRestr_symm_apply (U := domain) ⟨x⟩
      (y := z) (by exact hz)
    change ((Subtype.val : S → P) ∘
      ((chartAt P x.val).subtypeRestr (s := domain) ⟨x⟩).symm) z = z
    exact H.trans (by simp)
  have hm := mfderiv_comp y (openSubtypeInclusion_hasMFDerivAt (e.symm y)).mdifferentiableAt
    ((mdifferentiable_chart (I := IP) x).symm.mdifferentiableAt hy)
  change (show P →L[ℝ] P from mfderiv IP IP (A ∘ e.symm) y) =
    (show P →L[ℝ] P from mfderiv IP IP A (e.symm y)).comp
      (show P →L[ℝ] P from mfderiv IP IP e.symm y) at hm
  rw [incl_mfderiv, ContinuousLinearMap.id_comp] at hm
  exact hm.symm.trans ((h.mfderiv_eq (I := IP) (I' := IP)).trans (mfderiv_id (I := IP)))

private def nativeForm : Form P S 2 := fun _ => phaseOmega

private theorem nativeForm_inChart (x : S) :
    EqOn (Form.inChart nativeForm x) (fun _ : P => phaseOmega) (chartAt P x).target := by
  intro y hy
  change phaseOmega.compContinuousLinearMap (mfderiv IP IP (chartAt P x).symm y) = phaseOmega
  rw [inverseChart_mfderiv x y hy]
  ext v
  rfl

def symplectic : SymplecticForm P S :=
  ⟨nativeForm, by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      exact contDiffOn_const.congr (nativeForm_inChart x)
    · intro x y hy
      have h := nativeForm_inChart x
      rw [extDerivWithin_congr h (h hy)]
      ext v
      simp [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    · intro x u hu
      change ∀ v : P, phaseOmega ![u,v] = 0 at hu
      have hq (i : Fin 2) : u.1 i = 0 := (qTest u i).symm.trans
        ((phaseOmega_eval u (0,EuclideanSpace.single i 1)).symm.trans (hu (0,EuclideanSpace.single i 1)))
      have hp (i : Fin 2) : u.2 i = 0 := neg_eq_zero.mp ((pTest u i).symm.trans
        ((phaseOmega_eval u (EuclideanSpace.single i 1,0)).symm.trans (hu (EuclideanSpace.single i 1,0))))
      change (show P from u) = 0
      exact Prod.ext (by ext i; exact hq i) (by ext i; exact hp i)⟩

def momentum (i : Fin 2) (x : S) : ℝ := x.val.2 i

private theorem momentum_smooth (i : Fin 2) :
    ContMDiff IP IR ∞ (momentum i) :=
  (pL i).contDiff.contMDiff.comp incl_contMDiff

private theorem momentum_deriv (i : Fin 2) (x : S) :
    mfderiv IP IR (momentum i) x = pL i := by
  have h := ((pL i).hasFDerivAt (x := x.val)).hasMFDerivAt.comp x (openSubtypeInclusion_hasMFDerivAt x)
  exact h.mfderiv.trans (ContinuousLinearMap.comp_id _)

def system : HamiltonianSystem P S := ⟨symplectic,momentum 0,momentum_smooth 0⟩

def direction (i : Fin 2) : P := (EuclideanSpace.single i 1,0)

theorem momentum_hamiltonian (i : Fin 2) (x : S) :
    hamiltonianVector symplectic (momentum i) x = direction i := by
  let u : P := hamiltonianVector symplectic (momentum i) x
  have h (v : P) : phaseOmega ![u,v] = phaseOmega ![direction i,v] := by
    calc
      _ = mfderiv IP IR (momentum i) x v := canonicalHamiltonian_pairing symplectic _ _ v
      _ = v.2 i := by rw [momentum_deriv]; rfl
      _ = _ := by
        rw [phaseOmega_eval]
        simp [standardFormValue,direction,ite_mul]
  have hz (v : P) : phaseOmega ![u - direction i,v] = 0 := by
    change phaseOmega.curryLeft (u - direction i) ![v] = _
    rw [map_sub]
    change phaseOmega ![u,v] - phaseOmega ![direction i,v] = 0
    rw [h,sub_self]
  have he := (symplectic.isSymplectic.2.2 x (u - direction i) hz)
  exact sub_eq_zero.mp (show u - direction i = 0 from he)

theorem regular_zero : IsRegularIntegralValue (E := P) momentum (0 : V) := by
  intro x _
  let snd : P →L[ℝ] V := ContinuousLinearMap.snd ℝ V V
  have hFun : (fun q : S => WithLp.toLp 2 (fun i : Fin 2 => momentum i q)) =
      snd ∘ (Subtype.val : S → P) := by
    funext q
    ext i
    rfl
  have h := (snd.hasFDerivAt (x := x.val)).hasMFDerivAt.comp x (openSubtypeInclusion_hasMFDerivAt x)
  rw [hFun,h.mfderiv]
  exact fun y => ⟨(0,y),rfl⟩

theorem integrable : IsIntegrableFamily system momentum := by
  refine ⟨⟨0,rfl,rfl⟩,?_,momentum_smooth,?_,⟨univ,isOpen_univ,dense_univ,?_⟩⟩
  · simp [P,Module.finrank_prod]
  · intro i j
    funext x
    change Form.eval₂ symplectic.form x
      (hamiltonianVector symplectic (momentum i) x)
      (hamiltonianVector symplectic (momentum j) x) = 0
    rw [momentum_hamiltonian,momentum_hamiltonian]
    change phaseOmega ![direction i,direction j] = 0
    rw [phaseOmega_eval]
    simp [standardFormValue,direction]
  · intro x _
    classical
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have h := congrArg (fun l : P →ₗ[ℝ] ℝ => l (0,EuclideanSpace.single i 1)) ha
    fin_cases i <;> simpa [momentum_deriv, pL, smul_eq_mul, mul_ite] using h

end CannasHarness.Smooth.Ch18PointwiseComplete
