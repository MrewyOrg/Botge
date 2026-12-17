"""Procedural BotgeComposeArm-5R model (`mujoco.MjSpec`)."""

# mujoco-core 4.1.0 does not ship py.typed stubs. The calls below are the
# supported MjSpec / MjData API used to build and query the compose arm.
# pyright: reportMissingTypeStubs=false, reportUnknownMemberType=false, reportUnknownVariableType=false, reportUnknownArgumentType=false, reportAttributeAccessIssue=false, reportUnknownParameterType=false

from __future__ import annotations

from typing import Final

import mujoco
from controller import C1, C2, GRAVITY, I1_COM, I2_COM, M1, M2
from layout import (
    BAG_RIM_Z,
    BAG_X,
    BAG_Y,
    D_GRIP,
    L1,
    L2,
    RAIL_TOP_Z,
    STAGE_Y,
    TILE_DEPTH_BASE,
    TILE_DEPTH_OV,
    TILE_H,
    TILE_W,
    Z_BASE,
    PlannedSlot,
    plan_layout,
)

TIMESTEP_S: Final[float] = 0.002
WRIST_MASS_KG: Final[float] = 1e-4
WRIST_INERTIA: Final[tuple[float, float, float]] = (1e-6, 1e-6, 1e-6)
ROD_INERTIA_X: Final[float] = 1e-4
TILE_MASS_KG: Final[float] = 0.05
TILE_FRICTION: Final[tuple[float, float, float]] = (1.0, 0.01, 0.001)
TILE_SOLREF: Final[tuple[float, float]] = (0.01, 1.0)
# MuJoCo 4.1 `solimp` is length 5. The certified prefix is `(0.95, 0.99, 0.001)`.
TILE_SOLIMP: Final[tuple[float, float, float, float, float]] = (0.95, 0.99, 0.001, 0.5, 2.0)
BAG_INNER_X0: Final[float] = -0.55
BAG_INNER_X1: Final[float] = -0.25
BAG_INNER_Y0: Final[float] = -0.23
BAG_INNER_Y1: Final[float] = 0.03
WALL_THICKNESS_M: Final[float] = 0.008
RAIL_OFFSET_Y: Final[float] = 0.033
RAIL_HALF_X: Final[float] = 0.32
RAIL_HALF_Y: Final[float] = 0.07
PEDESTAL_RADIUS_M: Final[float] = 0.06
LINK1_RADIUS_M: Final[float] = 0.02
LINK2_RADIUS_M: Final[float] = 0.016
FINGER_PAD_M: Final[tuple[float, float, float]] = (0.004, 0.012, 0.04)
GRIP_OPEN_M: Final[float] = 0.03
FINGER_CLOSED_X: Final[float] = TILE_W / 2.0 + FINGER_PAD_M[0]
COLLISION_ALPHA: Final[float] = 0.45
SITE_ALPHA: Final[float] = 0.4
YAW_ARMATURE: Final[float] = 0.02
YAW_DAMPING: Final[float] = 0.2
WRIST_ARMATURE: Final[float] = 0.02
WRIST_DAMPING: Final[float] = 0.4
FINGER_ARMATURE: Final[float] = 0.02
IMP_RATIO: Final[float] = 10.0


def _weld_data() -> list[float]:
    """Relative weld that pins a tile origin to the wrist TCP with identity orientation.

    MuJoCo 4.1 stores `mjNEQDATA == 12`. This vector compiles to
    `relpose="0 0 -d_grip 1 0 0 0"`.
    """
    return [0.0, 0.0, 0.0, 0.0, 0.0, -D_GRIP, 1.0, 0.0, 0.0, 0.0, 1.0, 0.0]


def _inertial(
    body: object,
    mass: float,
    inertia: tuple[float, float, float],
    ipos: tuple[float, float, float],
) -> None:
    body.mass = mass
    body.ipos = list(ipos)
    body.inertia = list(inertia)
    body.explicitinertial = True


def _options(spec: mujoco.MjSpec) -> None:
    spec.modelname = 'botge_compose_arm_5r'
    spec.compiler.degree = False
    spec.option.timestep = TIMESTEP_S
    spec.option.integrator = mujoco.mjtIntegrator.mjINT_IMPLICITFAST
    spec.option.cone = mujoco.mjtCone.mjCONE_ELLIPTIC
    spec.option.gravity = [0.0, 0.0, -GRAVITY]
    spec.option.impratio = IMP_RATIO
    spec.default.geom.solref = [0.005, 1.0]


def _static_scene(spec: mujoco.MjSpec) -> None:
    world = spec.worldbody
    world.add_geom(
        name='tabletop',
        type=mujoco.mjtGeom.mjGEOM_PLANE,
        size=[0.0, 0.0, 0.05],
        contype=1,
        conaffinity=3,
        group=3,
        mass=0,
        rgba=[0.14, 0.16, 0.2, COLLISION_ALPHA],
        friction=list(TILE_FRICTION),
    )
    floor_half_z = RAIL_TOP_Z / 2.0
    world.add_geom(
        name='bag_floor',
        type=mujoco.mjtGeom.mjGEOM_BOX,
        pos=[BAG_X, BAG_Y, floor_half_z],
        size=[
            (BAG_INNER_X1 - BAG_INNER_X0) / 2.0,
            (BAG_INNER_Y1 - BAG_INNER_Y0) / 2.0,
            floor_half_z,
        ],
        contype=1,
        conaffinity=3,
        group=3,
        mass=0,
        rgba=[0.25, 0.32, 0.42, COLLISION_ALPHA],
        friction=list(TILE_FRICTION),
    )
    wall_center_z = (RAIL_TOP_Z + BAG_RIM_Z) / 2.0
    wall_half_z = (BAG_RIM_Z - RAIL_TOP_Z) / 2.0
    wall_half_t = WALL_THICKNESS_M / 2.0
    span_x = (BAG_INNER_X1 - BAG_INNER_X0) / 2.0 + WALL_THICKNESS_M
    span_y = (BAG_INNER_Y1 - BAG_INNER_Y0) / 2.0
    walls = (
        (
            'bag_wall_front',
            [BAG_X, BAG_INNER_Y0 - wall_half_t, wall_center_z],
            [span_x, wall_half_t, wall_half_z],
        ),
        (
            'bag_wall_back',
            [BAG_X, BAG_INNER_Y1 + wall_half_t, wall_center_z],
            [span_x, wall_half_t, wall_half_z],
        ),
        (
            'bag_wall_left',
            [BAG_INNER_X0 - wall_half_t, BAG_Y, wall_center_z],
            [wall_half_t, span_y, wall_half_z],
        ),
        (
            'bag_wall_right',
            [BAG_INNER_X1 + wall_half_t, BAG_Y, wall_center_z],
            [wall_half_t, span_y, wall_half_z],
        ),
    )
    for name, pos, size in walls:
        world.add_geom(
            name=name,
            type=mujoco.mjtGeom.mjGEOM_BOX,
            pos=pos,
            size=size,
            contype=1,
            conaffinity=3,
            group=3,
            mass=0,
            rgba=[0.32, 0.42, 0.55, COLLISION_ALPHA],
            friction=list(TILE_FRICTION),
        )
    world.add_geom(
        name='display_rail',
        type=mujoco.mjtGeom.mjGEOM_BOX,
        pos=[0.0, STAGE_Y - RAIL_OFFSET_Y, floor_half_z],
        size=[RAIL_HALF_X, RAIL_HALF_Y, floor_half_z],
        contype=1,
        conaffinity=3,
        group=3,
        mass=0,
        rgba=[0.22, 0.28, 0.36, COLLISION_ALPHA],
        friction=list(TILE_FRICTION),
    )
    world.add_geom(
        name='pedestal',
        type=mujoco.mjtGeom.mjGEOM_CYLINDER,
        pos=[0.0, 0.0, Z_BASE / 2.0],
        size=[PEDESTAL_RADIUS_M, Z_BASE / 2.0],
        contype=0,
        conaffinity=0,
        group=2,
        mass=0,
        rgba=[0.2, 0.45, 0.75, 1.0],
    )


def _add_arm(spec: mujoco.MjSpec) -> None:
    yaw = spec.worldbody.add_body(name='arm_yaw', pos=[0.0, 0.0, Z_BASE])
    yaw.add_joint(
        name='q0',
        type=mujoco.mjtJoint.mjJNT_HINGE,
        axis=[0.0, 0.0, 1.0],
        armature=YAW_ARMATURE,
        damping=YAW_DAMPING,
    )
    _inertial(yaw, WRIST_MASS_KG, WRIST_INERTIA, (0.0, 0.0, 0.0))
    yaw.add_geom(
        name='yaw_turret',
        type=mujoco.mjtGeom.mjGEOM_CYLINDER,
        pos=[0.0, 0.0, 0.0],
        size=[0.035, 0.02],
        contype=0,
        conaffinity=0,
        group=2,
        mass=0,
        rgba=[0.25, 0.55, 0.9, 1.0],
    )

    link1 = yaw.add_body(name='arm_link1')
    link1.add_joint(name='q1', type=mujoco.mjtJoint.mjJNT_HINGE, axis=[0.0, -1.0, 0.0])
    _inertial(link1, M1, (ROD_INERTIA_X, I1_COM, I1_COM), (C1, 0.0, 0.0))
    link1.add_geom(
        name='link1_capsule',
        type=mujoco.mjtGeom.mjGEOM_CAPSULE,
        fromto=[0.0, 0.0, 0.0, L1, 0.0, 0.0],
        size=[LINK1_RADIUS_M],
        contype=0,
        conaffinity=0,
        group=2,
        mass=0,
        rgba=[0.34, 0.62, 0.95, 1.0],
    )

    link2 = link1.add_body(name='arm_link2', pos=[L1, 0.0, 0.0])
    link2.add_joint(name='q2', type=mujoco.mjtJoint.mjJNT_HINGE, axis=[0.0, -1.0, 0.0])
    _inertial(link2, M2, (ROD_INERTIA_X, I2_COM, I2_COM), (C2, 0.0, 0.0))
    link2.add_geom(
        name='link2_capsule',
        type=mujoco.mjtGeom.mjGEOM_CAPSULE,
        fromto=[0.0, 0.0, 0.0, L2, 0.0, 0.0],
        size=[LINK2_RADIUS_M],
        contype=0,
        conaffinity=0,
        group=2,
        mass=0,
        rgba=[0.45, 0.72, 1.0, 1.0],
    )

    wrist = link2.add_body(name='arm_wrist', pos=[L2, 0.0, 0.0])
    wrist.add_joint(
        name='q3',
        type=mujoco.mjtJoint.mjJNT_HINGE,
        axis=[0.0, -1.0, 0.0],
        armature=WRIST_ARMATURE,
        damping=WRIST_DAMPING,
    )
    _inertial(wrist, WRIST_MASS_KG, WRIST_INERTIA, (0.0, 0.0, 0.0))
    wrist.add_geom(
        name='wrist_hub',
        type=mujoco.mjtGeom.mjGEOM_SPHERE,
        size=[0.02, 0.0, 0.0],
        contype=0,
        conaffinity=0,
        group=2,
        mass=0,
        rgba=[0.9, 0.55, 0.35, 1.0],
    )

    wrist_yaw = wrist.add_body(name='arm_wrist_yaw')
    wrist_yaw.add_joint(
        name='q4',
        type=mujoco.mjtJoint.mjJNT_HINGE,
        axis=[0.0, 0.0, 1.0],
        armature=WRIST_ARMATURE,
        damping=WRIST_DAMPING,
    )
    _inertial(wrist_yaw, WRIST_MASS_KG, WRIST_INERTIA, (0.0, 0.0, 0.0))
    wrist_yaw.add_geom(
        name='wrist_yaw_hub',
        type=mujoco.mjtGeom.mjGEOM_CYLINDER,
        size=[0.016, 0.012],
        contype=0,
        conaffinity=0,
        group=2,
        mass=0,
        rgba=[0.95, 0.7, 0.4, 1.0],
    )
    wrist_yaw.add_site(
        name='tcp',
        pos=[0.0, 0.0, -D_GRIP],
        size=[0.006, 0.006, 0.006],
        group=4,
        rgba=[0.25, 0.85, 0.45, SITE_ALPHA],
    )
    _add_fingers(wrist_yaw)


def _add_fingers(wrist_yaw: object) -> None:
    fingers = (
        ('finger_left', 'finger_l', -FINGER_CLOSED_X, [-1.0, 0.0, 0.0]),
        ('finger_right', 'finger_r', FINGER_CLOSED_X, [1.0, 0.0, 0.0]),
    )
    for body_name, joint_name, x_pos, axis in fingers:
        finger = wrist_yaw.add_body(name=body_name, pos=[x_pos, 0.0, -D_GRIP])
        finger.add_joint(
            name=joint_name,
            type=mujoco.mjtJoint.mjJNT_SLIDE,
            axis=axis,
            range=[0.0, GRIP_OPEN_M],
            armature=FINGER_ARMATURE,
            damping=WRIST_DAMPING,
        )
        _inertial(finger, WRIST_MASS_KG, WRIST_INERTIA, (0.0, 0.0, 0.0))
        finger.add_geom(
            name=f'{joint_name}_pad',
            type=mujoco.mjtGeom.mjGEOM_BOX,
            size=list(FINGER_PAD_M),
            contype=0,
            conaffinity=0,
            group=2,
            mass=0,
            rgba=[0.85, 0.86, 0.4, 1.0],
        )


def _add_tiles(spec: mujoco.MjSpec, slots: tuple[PlannedSlot, ...]) -> None:
    for slot in slots:
        depth = TILE_DEPTH_OV if slot.overlay else TILE_DEPTH_BASE
        tile = spec.worldbody.add_body(name=f'tile_{slot.index}', pos=list(slot.bag_xyz))
        tile.add_freejoint(name=f'tile_{slot.index}_free')
        tile.add_geom(
            name=f'tile_{slot.index}_collision',
            type=mujoco.mjtGeom.mjGEOM_BOX,
            size=[TILE_W / 2.0, depth / 2.0, TILE_H / 2.0],
            mass=TILE_MASS_KG,
            friction=list(TILE_FRICTION),
            solref=list(TILE_SOLREF),
            solimp=list(TILE_SOLIMP),
            contype=2,
            conaffinity=1,
            group=3,
            rgba=[0.85, 0.45, 0.3, COLLISION_ALPHA],
        )
        tile.add_geom(
            name=f'tile_{slot.index}_visual',
            type=mujoco.mjtGeom.mjGEOM_BOX,
            size=[TILE_W / 2.0, depth / 2.0, TILE_H / 2.0],
            mass=0,
            contype=0,
            conaffinity=0,
            group=2,
            rgba=[0.9, 0.92, 0.95, 1.0],
        )
        spec.add_equality(
            name=f'eq_tile_{slot.index}',
            type=mujoco.mjtEq.mjEQ_WELD,
            objtype=mujoco.mjtObj.mjOBJ_BODY,
            name1='arm_wrist_yaw',
            name2=f'tile_{slot.index}',
            active=False,
            data=_weld_data(),
        )


def _add_actuators(spec: mujoco.MjSpec) -> None:
    for index in range(5):
        motor = spec.add_actuator(
            name=f'act_q{index}',
            target=f'q{index}',
            trntype=mujoco.mjtTrn.mjTRN_JOINT,
        )
        motor.set_to_motor()
        motor.forcelimited = mujoco.mjtLimited.mjLIMITED_FALSE
    for actuator_name, joint_name in (('act_gl', 'finger_l'), ('act_gr', 'finger_r')):
        servo = spec.add_actuator(
            name=actuator_name,
            target=joint_name,
            trntype=mujoco.mjtTrn.mjTRN_JOINT,
        )
        servo.set_to_position(kp=40.0, dampratio=1.0)
        servo.ctrllimited = mujoco.mjtLimited.mjLIMITED_FALSE
        servo.forcelimited = mujoco.mjtLimited.mjLIMITED_FALSE


def build_spec(slots: tuple[PlannedSlot, ...]) -> mujoco.MjSpec:
    """Compile the tabletop, bag, rail, 5-DOF arm, and one free tile per slot."""
    spec = mujoco.MjSpec()
    _options(spec)
    _static_scene(spec)
    _add_arm(spec)
    _add_tiles(spec, slots)
    _add_actuators(spec)
    return spec


def export_reference_xml() -> str:
    """Serialize a base-plus-overlay reference scene for `mujoco-audit`."""
    _columns, slots = plan_layout((False, True))
    xml = build_spec(slots).to_xml()
    return str(xml)


def passive_pitch_bias(q1: float, q2: float) -> tuple[float, float]:
    """Return MuJoCo rest bias on `(q1, q2)` for comparison with `pitch_gravity`."""
    _columns, slots = plan_layout((False,))
    model = build_spec(slots).compile()
    data = mujoco.MjData(model)
    data.joint('q1').qpos[0] = q1
    data.joint('q2').qpos[0] = q2
    data.joint('q3').qpos[0] = -(q1 + q2)
    data.qvel[:] = 0.0
    mujoco.mj_forward(model, data)
    return (float(data.joint('q1').qfrc_bias[0]), float(data.joint('q2').qfrc_bias[0]))
