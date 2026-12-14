import CannasHarness.Chapter30ActualFlatTorusProductSymplectic

/-! The actual proper clock, genuinely free period-one action and
actual reference principal connection of the flat product model.
The principal phase is a real smooth closed one-form rather than
a globally defined angle or a supplied flat connection. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30NativeChern
open Ch30BookCircle
attribute [local instance] actualFlatNativeCirclePairChartedSpace actual_flat_circle_pair_isManifold
attribute [local instance] actualFlatPrincipalThreeChartedSpace actual_flat_principal_three_isManifold
attribute [local instance] actualFlatFreeProductChartedSpace actual_flat_free_product_isManifold
local notation "EC" => StockCircleModel
local notation "E₂" => (EC×EC)
local notation "T₂" => (Circle×Circle)
local notation "IC" => 𝓘(ℝ,EC)
local notation "I₂" => 𝓘(ℝ,E₂)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "P" => ActualFlatPrincipalThreeTorus
local notation "EP" => ActualFlatPrincipalThreeModel
local notation "IP" => 𝓘(ℝ,EP)
local notation "M" => ActualFlatFreeProduct
local notation "EM" => ActualFlatFreeProductModel
local notation "IM" => 𝓘(ℝ,EM)

def actualFlatTorusPrincipalPhases : SmoothAction EC Circle EP P where
  action g p := (p.1,g*p.2)
  one p := Prod.ext rfl (one_mul _)
  mul g h p := Prod.ext rfl (mul_assoc _ _ _)
  smooth := by
    rw [modelWithCornersSelf_prod]
    have hB : ContMDiff ((IC).prod ((I₂).prod IC)) I₂ ∞
        (fun p : Circle×P=>p.2.1) :=
      contMDiff_fst.comp contMDiff_snd
    have hC : ContMDiff ((IC).prod ((I₂).prod IC)) IC ∞
        (fun p : Circle×P=>p.1*p.2.2) :=
      contMDiff_fst.mul (contMDiff_snd.comp contMDiff_snd)
    exact hB.prodMk hC

theorem actual_flat_torus_principal_isFree : actualFlatTorusPrincipalPhases.IsFree := by
  intro p
  ext g
  change ((p.1,g*p.2)=p) ↔ g∈(⊥ : Subgroup Circle)
  rw [Subgroup.mem_bot]
  constructor
  · intro h
    have h' : g*p.2=p.2 := congrArg Prod.snd h
    exact mul_right_cancel (h'.trans (one_mul _).symm)
  · rintro rfl
    exact Prod.ext rfl (one_mul _)

def actualFlatTorusProductPhases : SmoothAction EC Circle EM M where
  action g p := (actualFlatTorusPrincipalPhases.action g p.1,p.2)
  one p := Prod.ext (actualFlatTorusPrincipalPhases.one p.1) rfl
  mul g h p := Prod.ext (actualFlatTorusPrincipalPhases.mul g h p.1) rfl
  smooth := by
    rw [modelWithCornersSelf_prod]
    have hP : ContMDiff ((IC).prod ((IP).prod IR)) IP ∞
        (fun p : Circle×M=>actualFlatTorusPrincipalPhases.action p.1 p.2.1) :=
      actualFlatTorusPrincipalPhases.smooth.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))
    exact hP.prodMk (contMDiff_snd.comp contMDiff_snd)

theorem actual_flat_torus_product_isFree : actualFlatTorusProductPhases.IsFree := by
  intro p
  ext g
  change ((actualFlatTorusPrincipalPhases.action g p.1,p.2)=p) ↔ g∈(⊥ : Subgroup Circle)
  rw [←actual_flat_torus_principal_isFree p.1]
  constructor
  · exact fun h=>congrArg Prod.fst h
  · intro h
    exact Prod.ext h rfl

def actualFlatTorusPositiveClock : M→ℝ := Prod.snd

theorem actual_flat_torus_positive_clock_proper : IsProperMap actualFlatTorusPositiveClock :=
  isProperMap_snd_of_compactSpace

theorem actual_flat_torus_positive_clock_surj : Surjective actualFlatTorusPositiveClock :=
  fun t=>⟨(((1,1),1),t),rfl⟩

theorem actual_flat_torus_positive_clock_smooth : ContMDiff IM IR ∞ actualFlatTorusPositiveClock := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_snd

/-- The literal level is exactly the actual three-torus, with the
same product phase action, not an abstract quotient supplied as input. -/
def actualFlatTorusLevelHomeomorph (t : ℝ) : {p : M // actualFlatTorusPositiveClock p=t}≃ₜP where
  toFun p := p.val.1
  invFun p := ⟨(p,t),rfl⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl p.property.symm
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _

def actualFlatTorusPrincipalProjection : P→T₂ := Prod.fst

def actualFlatTorusPrincipalAtlas :
    BookNativeStockCircleAtlas (E:=E₂) actualFlatTorusPrincipalProjection actualFlatTorusPrincipalPhases where
  projectionSmooth := by rw [modelWithCornersSelf_prod]; exact contMDiff_fst
  free := fun _ _ _ h=>mul_right_cancel (congrArg Prod.snd h)
  cover :=
    { Index := Unit
      opens := fun _=>univ
      open_opens := fun _=>isOpen_univ
      covers := fun _=>⟨(),mem_univ _⟩ }
  sec := fun _ q=>(q,1)
  secProject := fun _ _ _=>rfl
  secSmooth := by
    intro i
    rw [modelWithCornersSelf_prod]
    have hI : ContMDiff I₂ I₂ ∞ (id:T₂→T₂) := contMDiff_id
    have hU : ContMDiff I₂ IC ∞ (fun _ : T₂=>(1:Circle)) := contMDiff_const
    exact (hI.prodMk hU).contMDiffOn
  coord := fun _=>Prod.snd
  coordSmooth := by
    intro i
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd.contMDiffOn
  coordRecovers := fun _ p _=>Prod.ext rfl (mul_one _)

def actualFlatTorusPrincipalConnection : Form EP P 1 :=
  actualFlatTorusPrincipalAtlas.phaseDifferential ()

theorem actual_flat_torus_connection_smooth : actualFlatTorusPrincipalConnection.IsSmooth := by
  let A := actualFlatTorusPrincipalAtlas
  exact (book_native_cech_smoothOn_univ _).mp
    (book_native_period_one_phase_differential_smoothOn univ isOpen_univ (A.coord ())
      (A.coordSmooth ()))

theorem actual_flat_torus_connection_zero_curvature :
    Form.exteriorDerivative actualFlatTorusPrincipalConnection =
      Form.pullback actualFlatTorusPrincipalProjection (0:Form E₂ T₂ 2) := by
  let A := actualFlatTorusPrincipalAtlas
  funext p
  rw [show Form.exteriorDerivative actualFlatTorusPrincipalConnection p=0 from
    book_native_period_one_phase_differential_closedOn univ isOpen_univ (A.coord ())
      (A.coordSmooth ()) p (mem_univ _)]
  ext v
  rfl

theorem actual_flat_torus_connection_period_one (p : P) :
    Form.eval₁ actualFlatTorusPrincipalConnection p
      ((show ℝ→L[ℝ]EP from mfderiv IR IP
        (fun t : ℝ=>actualFlatTorusPrincipalPhases.action (actualBookCircleExp t) p) 0) 1)=1 :=
  actualFlatTorusPrincipalAtlas.phaseDifferential_period_one (fun _ _=>rfl) () p (mem_univ _)

theorem actual_flat_torus_connection_invariant (g : Circle) (p : P) (v : EP) :
    Form.eval₁ actualFlatTorusPrincipalConnection (actualFlatTorusPrincipalPhases.action g p)
      ((show EP→L[ℝ]EP from mfderiv IP IP (actualFlatTorusPrincipalPhases.action g) p) v)=
        Form.eval₁ actualFlatTorusPrincipalConnection p v :=
  actualFlatTorusPrincipalAtlas.phaseDifferential_action
    (fun _ _=>rfl) () g p (mem_univ _) v

#print axioms actual_flat_torus_product_isFree
#print axioms actual_flat_torus_positive_clock_proper
#print axioms actualFlatTorusLevelHomeomorph
#print axioms actual_flat_torus_connection_zero_curvature
#print axioms actual_flat_torus_connection_period_one
#print axioms actual_flat_torus_connection_invariant
end CannasHarness.Smooth.Ch30NativeChern
