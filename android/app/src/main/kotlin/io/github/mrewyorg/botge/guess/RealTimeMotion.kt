package io.github.mrewyorg.botge.guess

import androidx.compose.ui.MotionDurationScale

/** Runs animations in real time whatever the system animation scale, for game timers. */
internal object RealTimeMotion : MotionDurationScale {
    override val scaleFactor: Float = 1f
}
