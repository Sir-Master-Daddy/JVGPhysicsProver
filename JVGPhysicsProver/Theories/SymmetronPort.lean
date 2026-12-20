import JVGPhysicsProver.Models.ScreenedScalar

/-!
# Port: symmetron benchmark arithmetic on JVGPhysicsProver
-/

namespace JVGPhysicsProver.Theories.SymmetronPort
open JVGPhysicsProver JVGPhysicsProver.Core.Constants JVGPhysicsProver.Models.ScreenedScalar
noncomputable section

def M_eV : ℝ := 1e-3 * 2.435e27
def rhoC_eV4 : ℝ := 300 * (rhoCrit_GeVcm3_per_h2.value * h.value ^ 2) * 1e9 * hbarc_eVcm.value ^ 3

theorem rhoC_value : 1.095e-8 < rhoC_eV4 ∧ rhoC_eV4 < 1.105e-8 := by
  unfold rhoC_eV4 rhoCrit_GeVcm3_per_h2 h hbarc_eVcm; norm_num

theorem mu_value : 4.30e-29 < Real.sqrt 1.10e-8 / M_eV ∧ Real.sqrt 1.10e-8 / M_eV < 4.32e-29 := by
  have h1 : (1.0488e-4 : ℝ) < Real.sqrt 1.10e-8 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 1.10e-8 < (1.0489e-4 : ℝ) := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num
  unfold M_eV
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem compton_148kpc :
    148 < hbarc_eVm.value / 4.31e-29 / kpc_m.value ∧ hbarc_eVm.value / 4.31e-29 / kpc_m.value < 149 := by
  unfold hbarc_eVm kpc_m; norm_num

/-- Solver Table I, β = 0.2 row = 0.04 × β = 1 row (convention β²·F). -/
theorem tableI_beta02 :
    |tracerExcess 0.2 0.0517 1 - 0.00207| < 5e-6 ∧ |tracerExcess 0.2 0.688 1 - 0.0275| < 5e-5 := by
  unfold tracerExcess; norm_num [abs_lt]

/-- β-free signature: gas/star excess ratio for Q = 0.146 and 0.095. -/
theorem gas_star_ratio :
    6.8 < tracerExcess 1 1 1 / tracerExcess 1 1 0.146 ∧
    tracerExcess 1 1 1 / tracerExcess 1 1 0.095 < 10.6 := by
  unfold tracerExcess; norm_num

end
end JVGPhysicsProver.Theories.SymmetronPort
